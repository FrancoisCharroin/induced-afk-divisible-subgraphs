r"""
Automated Cross-Verification of LaTeX Tables, Inline Constants, Lean 4
Declarations, and BibTeX Citations for Induced AFK (v2).

100% pure Python (stdlib only), zero hardcoded local paths — resolves all paths
relative to `Path(__file__).resolve().parent.parent`, supporting both
`paper/induced_afk_v2.tex` and fallback `paper/induced_afk.tex`.

Exits with code 0 iff 0 mismatches are found across all checks:
  1. Table 1 (tab:master): every numerical cell & Type code (PP / Non-PP).
  2. Table 2 (tab:lb): every certified mixed-degree peak, alpha*, mu*, ratio,
     and certified interval upper bound.
  3. Fixed-p Witness Table (tab:fixedp): all 11 bipartite + 6 linear hypergraph
     (D, p_witness, M_tail) entries.
  4. Inline numerical constants in Theorem 1(c), Theorem 3, Section 2.1,
     Section 4.3, Section 5.2, and Appendix A (plus negative checks forbidding
     stale v1 values like 0.0298 or legacy script filenames).
  5. Table 3 (tab:lean) and Appendix A counts against actual `lean/*.lean`
     files, exhaustive `VerifyAxioms.lean` coverage, and 0-sorry/admit/native_decide.
  6. Every `\cite{...}` key in the `.tex` against `paper/refs.bib`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


BASE_DIR = Path(__file__).resolve().parent.parent


def find_tex_path(cli_tex: Optional[str] = None) -> Path:
    if cli_tex:
        p = Path(cli_tex)
        if not p.is_absolute():
            p = BASE_DIR / p
        return p
    v2 = BASE_DIR / "paper" / "induced_afk_v2.tex"
    if v2.exists():
        return v2
    v1 = BASE_DIR / "paper" / "induced_afk.tex"
    if v1.exists():
        return v1
    raise FileNotFoundError(f"Could not locate paper/induced_afk_v2.tex or paper/induced_afk.tex under {BASE_DIR}")


def strip_tex_comments(tex: str) -> str:
    """Removes LaTeX `%` comments (preserving escaped `\\%`)."""
    out_lines = []
    for line in tex.splitlines():
        m = re.search(r"(?<!\\)%", line)
        out_lines.append(line[: m.start()] if m else line)
    return "\n".join(out_lines)


def extract_table_by_label(tex: str, label: str) -> str:
    """Extracts the full \\begin{table}...\\end{table} environment containing \\label{<label>}."""
    pattern = re.compile(r"\\begin\{table\*?\}.*?\\end\{table\*?\}", re.DOTALL)
    for m in pattern.finditer(tex):
        block = m.group(0)
        if f"\\label{{{label}}}" in block:
            return block
    raise ValueError(f"Table with \\label{{{label}}} not found in manuscript.")


def parse_tabular_rows(table_block: str) -> List[List[str]]:
    """Extracts data rows between \\midrule and \\bottomrule (supporting multiple midrules)."""
    m = re.search(r"\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", table_block, re.DOTALL)
    if not m:
        raise ValueError("Could not find \\midrule ... \\bottomrule inside tabular.")
    body = m.group(1)
    # Remove midrules, subheader multicolumn rows, and spacing macros
    raw_rows = re.split(r"\\\\(?:\[[^\]]*\])?", body)
    parsed: List[List[str]] = []
    for raw in raw_rows:
        line = raw.strip()
        if not line:
            continue
        # Strip leading \midrule or \addlinespace
        line = re.sub(r"\\(?:midrule|cmidrule(?:\([^)]*\))?\{[^}]*\}|addlinespace(?:\[[^\]]*\])?)", "", line).strip()
        if not line:
            continue
        if "\\multicolumn" in line:
            continue
        cells = [c.strip() for c in line.split("&")]
        if len(cells) >= 2:
            parsed.append(cells)
    return parsed


def clean_cell_text(cell: str) -> str:
    """Normalizes a LaTeX table cell into plain text for comparison."""
    s = cell.strip()
    # Remove footnote superscripts like $^*$, $^\ddagger$, $^{\ddagger}$, $^\dagger$ (preserving 10^{-5} exponents!)
    s = re.sub(r"\$\s*\^\s*(?:\{\\?(?:dagger|ddagger|ast|\*|†|‡)\}|\\(?:dagger|ddagger|ast)|[*†‡])\s*\$", "", s)
    s = re.sub(r"\^\s*(?:\{\\?(?:dagger|ddagger|ast|\*|†|‡)\}|\\(?:dagger|ddagger|ast)|[*†‡])", "", s)
    # Remove \texttt{...}, \text{...}, \emph{...}, \textbf{...}
    for _ in range(3):
        s = re.sub(r"\\(?:texttt|text|emph|textbf|mathrm)\{([^}]*)\}", r"\1", s)
    s = s.replace("\\_", "_")
    s = s.replace("\\ge", "").replace("\\geq", "").replace("\\le", "").replace("\\leq", "")
    s = s.replace("\\,", "").replace("{,}", "").replace("$", "").replace("\\allowbreak", "")
    s = re.sub(r"\s+", " ", s).strip()
    return s


def parse_int_cell(cell: str) -> Optional[int]:
    txt = clean_cell_text(cell).replace(",", "").strip()
    if txt in ("---", "--", "-", "\\text{---}", ""):
        return None
    m = re.search(r"-?\d+", txt)
    if not m:
        raise ValueError(f"Could not parse integer from cell {cell!r} (cleaned: {txt!r})")
    return int(m.group(0))


def parse_float_cell(cell: str) -> Optional[float]:
    txt = clean_cell_text(cell).replace(",", "").replace("−", "-").strip()
    if txt in ("---", "--", "-", ""):
        return None
    # Handle scientific notation like -2.45 \times 10^{-4} or plain decimal
    m_sci = re.search(r"([+-]?\d+(?:\.\d+)?)\s*\\times\s*10\^\{?([+-]?\d+)\}?", txt)
    if m_sci:
        return float(m_sci.group(1)) * (10.0 ** int(m_sci.group(2)))
    m = re.search(r"[+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?", txt)
    if not m:
        raise ValueError(f"Could not parse float from cell {cell!r} (cleaned: {txt!r})")
    return float(m.group(0))


def parse_lean_declarations(lean_path: Path) -> Tuple[int, List[Tuple[str, str]], List[str]]:
    """
    Returns (line_count, [(kind, name), ...], hygiene_violations) for a Lean 4 file.
    Excludes block/line comments when scanning for forbidden tokens.
    """
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    # Strip /- ... -/ block comments (including docstrings) and -- line comments
    no_block = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    code_lines = []
    for ln in no_block.splitlines():
        idx = ln.find("--")
        code_lines.append(ln[:idx] if idx != -1 else ln)
    code = "\n".join(code_lines)

    decls: List[Tuple[str, str]] = []
    decl_pat = re.compile(
        r"^(?:noncomputable\s+)?(def|lemma|theorem)\s+([A-Za-z0-9_']+)",
        re.MULTILINE,
    )
    for m in decl_pat.finditer(code):
        decls.append((m.group(1), m.group(2)))

    hygiene: List[str] = []
    for bad in ["sorry", "admit", "axiom", "native_decide", "unsafe", "extern", "partial", "set_option"]:
        if re.search(rf"\b{bad}\b", code):
            hygiene.append(f"{lean_path.name} contains forbidden token `{bad}` in code")
    return len(lines), decls, hygiene


def verify_all(tex_path: Path, cert_path: Path, bib_path: Path, lean_dir: Path) -> List[str]:
    mismatches: List[str] = []
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    raw_tex = tex_path.read_text(encoding="utf-8")
    tex = strip_tex_comments(raw_tex)

    # -----------------------------------------------------------------------
    # 1. Table 1 (tab:master)
    # -----------------------------------------------------------------------
    try:
        tab1_block = extract_table_by_label(tex, "tab:master")
        if re.search(r"&\s*CP\s*&", tab1_block):
            mismatches.append("Table 1 still contains deprecated `CP` type code (must be `Non-PP`).")
        tab1_rows = parse_tabular_rows(tab1_block)
        expected_t1 = cert["block3_fixed_p_and_tables"]["table1_master"]
        if len(tab1_rows) != len(expected_t1):
            mismatches.append(f"Table 1 row count mismatch: tex={len(tab1_rows)} vs cert={len(expected_t1)}")
        else:
            for cells, exp in zip(tab1_rows, expected_t1):
                if len(cells) < 8:
                    mismatches.append(f"Table 1 row for q={exp['q']} has fewer than 8 columns: {cells}")
                    continue
                q_t = parse_int_cell(cells[0])
                typ_t = clean_cell_text(cells[1])
                cq_t = parse_float_cell(cells[2])
                lb_t = parse_int_cell(cells[3])
                fp_t = parse_int_cell(cells[4])
                unif_t = parse_int_cell(cells[5])
                wang_t = parse_int_cell(cells[6])
                lin_t = parse_float_cell(cells[7])
                if q_t != exp["q"]:
                    mismatches.append(f"Table 1 q mismatch: {q_t} != {exp['q']}")
                if typ_t != exp["type"]:
                    mismatches.append(f"Table 1 q={exp['q']} type mismatch: {typ_t!r} != {exp['type']!r}")
                if cq_t is None or abs(cq_t - exp["C_q"]) > 1e-3:
                    mismatches.append(f"Table 1 q={exp['q']} C_q mismatch: {cq_t} != {exp['C_q']}")
                if lb_t != exp["lower_bound"]:
                    mismatches.append(f"Table 1 q={exp['q']} lower_bound mismatch: {lb_t} != {exp['lower_bound']}")
                if fp_t != exp["fixed_p_ub"]:
                    mismatches.append(f"Table 1 q={exp['q']} fixed_p_ub mismatch: {fp_t} != {exp['fixed_p_ub']}")
                if unif_t != exp["uniform_p_2q2Cq"]:
                    mismatches.append(f"Table 1 q={exp['q']} 2q^2 C_q mismatch: {unif_t} != {exp['uniform_p_2q2Cq']}")
                if wang_t != exp["wang_2026_ub"]:
                    mismatches.append(f"Table 1 q={exp['q']} Wang UB mismatch: {wang_t} != {exp['wang_2026_ub']}")
                if lin_t is None or abs(lin_t - exp["linear_coeff"]) > 1e-5:
                    mismatches.append(f"Table 1 q={exp['q']} linear_coeff mismatch: {lin_t} != {exp['linear_coeff']}")
    except Exception as exc:
        mismatches.append(f"Table 1 check error: {exc}")

    # -----------------------------------------------------------------------
    # 2. Table 2 (tab:lb)
    # -----------------------------------------------------------------------
    try:
        tab2_block = extract_table_by_label(tex, "tab:lb")
        tab2_rows = parse_tabular_rows(tab2_block)
        expected_t2 = cert["block1_config_model"]["table2_certified_rows"]
        if len(tab2_rows) != len(expected_t2):
            mismatches.append(f"Table 2 row count mismatch: tex={len(tab2_rows)} vs cert={len(expected_t2)}")
        else:
            for cells, exp in zip(tab2_rows, expected_t2):
                if len(cells) < 7:
                    mismatches.append(f"Table 2 row for q={exp['q']} has too few columns: {cells}")
                    continue
                q_t = parse_int_cell(cells[0])
                d_t = parse_int_cell(cells[1])
                lb_t = parse_int_cell(cells[2])
                rat_t = parse_float_cell(cells[3])
                psi_t = parse_float_cell(cells[4])
                alp_t = parse_float_cell(cells[5])
                if q_t != exp["q"]:
                    mismatches.append(f"Table 2 q mismatch: {q_t} != {exp['q']}")
                if d_t != exp["d_max"]:
                    mismatches.append(f"Table 2 q={exp['q']} d_max mismatch: {d_t} != {exp['d_max']}")
                if lb_t != exp["proven_lb"]:
                    mismatches.append(f"Table 2 q={exp['q']} proven_lb mismatch: {lb_t} != {exp['proven_lb']}")
                if rat_t is None or abs(rat_t - exp["d_max_over_q32"]) > 1e-4:
                    mismatches.append(f"Table 2 q={exp['q']} ratio mismatch: {rat_t} != {exp['d_max_over_q32']}")
                exp_psi = exp["peaks"]["mixed_deg_psi_6dec"]
                if psi_t is None or abs(psi_t - exp_psi) > 1.5e-6:
                    mismatches.append(f"Table 2 q={exp['q']} mixed peak Psi mismatch: {psi_t} != {exp_psi}")
                exp_alp = exp["peaks"]["mixed_deg_alpha_4dec"]
                if alp_t is None or abs(alp_t - exp_alp) > 1.5e-4:
                    mismatches.append(f"Table 2 q={exp['q']} alpha* mismatch: {alp_t} != {exp_alp}")
                # Column 6: mu* (if >= 8 cols, also check certified iv UB column(s))
                if len(cells) >= 8:
                    mu_t = parse_float_cell(cells[6])
                    exp_mu = exp["peaks"]["mixed_deg_mu_5dec"]
                    if mu_t is None or abs(mu_t - exp_mu) > 1.5e-4:
                        mismatches.append(f"Table 2 q={exp['q']} mu* mismatch: {mu_t} != {exp_mu}")
                    # Check certified iv UB column (col 7; or cols 7 & 8 if gen & bip separate)
                    ub_col = parse_float_cell(cells[7])
                    if ub_col is None or ub_col >= 0:
                        mismatches.append(f"Table 2 q={exp['q']} certified iv UB not strictly negative: {ub_col}")
                    else:
                        # Must be strictly outward-sound (>= true certified UB) AND match within rounding
                        if len(cells) >= 9 and parse_float_cell(cells[8]) is not None and parse_float_cell(cells[8]) < 0:
                            ub_bip_col = parse_float_cell(cells[8])
                            if exp["cert_sup_gen_ub"] > ub_col + 1e-12:
                                mismatches.append(f"Table 2 q={exp['q']} cert_sup_gen_ub unsoundly tighter than certified UB: printed {ub_col} < cert {exp['cert_sup_gen_ub']}")
                            if exp["cert_sup_bip_ub"] > ub_bip_col + 1e-12:
                                mismatches.append(f"Table 2 q={exp['q']} cert_sup_bip_ub unsoundly tighter than certified UB: printed {ub_bip_col} < cert {exp['cert_sup_bip_ub']}")
                            if abs(ub_col - exp["cert_sup_gen_ub"]) > 2e-5:
                                mismatches.append(f"Table 2 q={exp['q']} cert_sup_gen_ub mismatch: {ub_col} vs {exp['cert_sup_gen_ub']}")
                            if abs(ub_bip_col - exp["cert_sup_bip_ub"]) > 2e-5:
                                mismatches.append(f"Table 2 q={exp['q']} cert_sup_bip_ub mismatch: {ub_bip_col} vs {exp['cert_sup_bip_ub']}")
                        else:
                            worst_ub = max(exp["cert_sup_gen_ub"], exp["cert_sup_bip_ub"])
                            if worst_ub > ub_col + 1e-12:
                                mismatches.append(f"Table 2 q={exp['q']} certified iv UB unsoundly tighter than certified worst UB: printed {ub_col} < cert {worst_ub}")
                            if abs(ub_col - worst_ub) > 2e-5 and abs(ub_col - exp["cert_sup_gen_ub"]) > 2e-5:
                                mismatches.append(f"Table 2 q={exp['q']} certified iv UB mismatch: {ub_col} vs gen={exp['cert_sup_gen_ub']}, bip={exp['cert_sup_bip_ub']}")
    except Exception as exc:
        mismatches.append(f"Table 2 check error: {exc}")

    # -----------------------------------------------------------------------
    # 3. Fixed-p Witness Table (tab:fixedp)
    # -----------------------------------------------------------------------
    try:
        tabfp_block = extract_table_by_label(tex, "tab:fixedp")
        tabfp_rows = parse_tabular_rows(tabfp_block)
        exp_bip = cert["block3_fixed_p_and_tables"]["bipartite_fixed_p_witnesses"]
        exp_hyp = cert["block3_fixed_p_and_tables"]["linear_hypergraph_fixed_p_witnesses"]
        # Match every expected bipartite and hypergraph entry by its (D, p_witness, M_tail)
        cleaned_rows = [[clean_cell_text(c) for c in r] for r in tabfp_rows]
        if len(cleaned_rows) != len(exp_bip) + len(exp_hyp):
            mismatches.append(
                f"Fixed-p witness table row count mismatch: tex={len(cleaned_rows)} vs expected={len(exp_bip) + len(exp_hyp)}"
            )
        else:
            for idx, exp in enumerate(exp_bip):
                r = cleaned_rows[idx]
                joined = " | ".join(r)
                if str(exp["D"]) not in joined.replace(",", ""):
                    mismatches.append(f"Fixed-p table row {idx} (bip q={exp['q']}) missing D={exp['D']}: {r}")
                if exp["p_witness"] not in joined:
                    mismatches.append(f"Fixed-p table row {idx} (bip q={exp['q']}) missing p={exp['p_witness']}: {r}")
                if str(exp["M_tail"]) not in joined.replace(",", ""):
                    mismatches.append(f"Fixed-p table row {idx} (bip q={exp['q']}) missing M_tail={exp['M_tail']}: {r}")
            for jdx, exp in enumerate(exp_hyp):
                r = cleaned_rows[len(exp_bip) + jdx]
                joined = " | ".join(r)
                if str(exp["D"]) not in joined.replace(",", ""):
                    mismatches.append(f"Fixed-p table hyp row ({exp['k']},{exp['q']}) missing D={exp['D']}: {r}")
                if exp["p_witness"] not in joined:
                    mismatches.append(f"Fixed-p table hyp row ({exp['k']},{exp['q']}) missing p={exp['p_witness']}: {r}")
                if str(exp["M_tail"]) not in joined.replace(",", ""):
                    mismatches.append(f"Fixed-p table hyp row ({exp['k']},{exp['q']}) missing M_tail={exp['M_tail']}: {r}")
    except Exception as exc:
        mismatches.append(f"Fixed-p witness table check error: {exc}")

    # -----------------------------------------------------------------------
    # 4. Inline Numerical Constants & Stale-v1 Negative Checks
    # -----------------------------------------------------------------------
    tex_flat = re.sub(r"(?<=\d),(?=\d)", "", tex.replace("{,}", ""))

    # Stale v1 bugs that MUST NOT exist anywhere in v2 manuscript
    if "0.0298" in tex_flat:
        mismatches.append("Stale buggy bipartite Regime-1 cutoff `0.0298` still appears in manuscript!")
    if "13436929" in tex_flat:
        mismatches.append("Stale float-rounding bug `13,436,929` (must be exact `13,436,928`) still appears in manuscript!")
    allowed_scripts = {"certify_afk.py", "verify_afk_tables.py"}
    scripts_dir = BASE_DIR / "scripts"
    py_refs = re.findall(r"[A-Za-z0-9_\\/-]+\.py\b", tex)
    if not py_refs:
        mismatches.append("No Python script references (*.py) found in manuscript!")
    for raw_ref in sorted(set(py_refs)):
        norm_ref = raw_ref.replace(r"\_", "_")
        basename = norm_ref.split("/")[-1]
        if basename not in allowed_scripts or not (scripts_dir / basename).is_file():
            mismatches.append(
                f"Manuscript cites unknown or missing Python script `{norm_ref}` (allowed existing scripts: {sorted(allowed_scripts)})!"
            )
    if "a = 0$ in Davenport bounds" in tex or "a=0$ in Davenport bounds" in tex:
        mismatches.append("False Lean claim `$a = 0$ in Davenport bounds` still appears in manuscript!")
    if "(H.induce F).degree" in tex:
        mismatches.append("Shorthand `(H.induce F).degree` still appears (must be `(H.induce (F : Set V)).degree`)!")

    # Theorem 1(c) inline bounds
    for exp in cert["block3_fixed_p_and_tables"]["bipartite_fixed_p_witnesses"]:
        if exp["q"] == 2:
            continue
        pat = rf"\\Dbip\({exp['q']}\)\s*\\le\s*{exp['D']}"
        if not re.search(pat, tex_flat):
            mismatches.append(f"Theorem 1(c) missing inline bound \\Dbip({exp['q']}) \\le {exp['D']}")

    # Theorem 3 inline bounds (all 10 moduli q in {3..10, 12, 16})
    expected_lbs = {3: cert["block2_heawood_q3"]["proves_D_bip_3_ge"]}
    for r in cert["block1_config_model"]["table2_certified_rows"]:
        expected_lbs[r["q"]] = r["proven_lb"]
    for q_val, lb_val in expected_lbs.items():
        pat = rf"\\Dbip\({q_val}\)\s*\\ge\s*{lb_val}"
        if not re.search(pat, tex_flat):
            mismatches.append(f"Theorem 3 missing inline lower bound \\Dbip({q_val}) \\ge {lb_val}")

    # Section 2.1 inline check (q=4, p=0.065934, 0.00203)
    for tok in ["0.065934", "0.00203"]:
        if tok not in tex_flat:
            mismatches.append(f"Section 2.1 missing certified constant `{tok}`")

    # Section 4.3 inline checks
    row4 = next(r for r in cert["block1_config_model"]["table2_certified_rows"] if r["q"] == 4)
    fn_checks = cert["block1_config_model"]["finite_n_checks_q4_d6_n1000"]
    sec43_tokens = [
        row4["regime1"]["eps_gen_cert"],  # 0.00655
        f"{row4['regime1']['two_eps_bip_cert']:.4f}",  # 0.0149
        f"{row4['peaks']['mixed_deg_psi_6dec']:.6f}",  # -0.024630
        f"{row4['peaks']['mixed_deg_alpha_4dec']:.4f}",  # 0.5507
        f"{fn_checks['general_rate']:.6f}",  # -0.027699
        f"{fn_checks['bipartite_rate_per_vertex']:.6f}",  # -0.025992
        f"{row4['next_nonmult_witness']['psi_6dec']:.6f}",  # 0.051498
        f"{cert['block2_heawood_q3']['first_moment_q3_d4_failure']['psi_4_3']:.6f}",  # 0.013251
    ]
    for tok in sec43_tokens:
        if tok not in tex_flat:
            mismatches.append(f"Section 4.3 missing certified constant `{tok}`")
    # Check left-endpoint value (-0.027066 or -0.02707)
    left_val = row4["left_boundary_psi_gen"]
    if f"{left_val:.6f}" not in tex_flat and f"{left_val:.5f}" not in tex_flat:
        mismatches.append(f"Section 4.3 missing left-endpoint value `{left_val:.6f}` (or `{left_val:.5f}`)")

    # Section 5.2 inline linear hypergraph bounds
    for exp in cert["block3_fixed_p_and_tables"]["linear_hypergraph_fixed_p_witnesses"]:
        pat = rf"\\Dlin\({exp['k']},\s*{exp['q']}\)\s*\\le\s*{exp['D']}"
        if not re.search(pat, tex_flat):
            mismatches.append(f"Section 5.2 missing inline bound \\Dlin({exp['k']}, {exp['q']}) \\le {exp['D']}")

    # Appendix A constructive witnesses (percentages + accurate Delta_1 / Delta_2)
    b4 = cert["block4_auxiliary_and_witnesses"]
    for item in b4["constructive_bipartite_milp"]:
        if f"{item['F_pct']:.1f}" not in tex_flat:
            mismatches.append(f"Appendix A missing bipartite MILP coverage `{item['F_pct']:.1f}%`")
    f13 = b4["constructive_3graphs"]["affine_F13_3graph"]
    k22 = b4["constructive_3graphs"]["nonlinear_7xK22_3graph"]
    for tok in [
        f"{f13['F_total']}/{f13['total_vertices']}",
        f"{k22['F_total']}/{k22['total_vertices']}",
        str(f13["global_Delta_2_H"]),
        str(k22["global_Delta_2_H"]),
    ]:
        if tok not in tex_flat:
            mismatches.append(f"Appendix A missing constructive 3-graph datum `{tok}`")

    # -----------------------------------------------------------------------
    # 5. Lean 4 Files, Table 3 (tab:lean), Line/Decl Counts & Axiom Coverage
    # -----------------------------------------------------------------------
    ind_path = lean_dir / "InducedAFK.lean"
    hea_path = lean_dir / "HeawoodMod3.lean"
    ver_path = lean_dir / "VerifyAxioms.lean"
    for p in (ind_path, hea_path, ver_path):
        if not p.exists():
            mismatches.append(f"Missing Lean file: {p}")

    if ind_path.exists() and hea_path.exists() and ver_path.exists():
        ind_lines, ind_decls, ind_hyg = parse_lean_declarations(ind_path)
        hea_lines, hea_decls, hea_hyg = parse_lean_declarations(hea_path)
        mismatches.extend(ind_hyg)
        mismatches.extend(hea_hyg)

        ind_names = {name for _, name in ind_decls}
        hea_names = {name for _, name in hea_decls}
        all_lean_names = ind_names | hea_names

        # Check VerifyAxioms.lean covers 100% of public declarations in both modules
        ver_text = ver_path.read_text(encoding="utf-8")
        printed = set(re.findall(r"#print\s+axioms\s+([A-Za-z0-9_.']+)", ver_text))
        for name in sorted(ind_names):
            if f"InducedAFK.{name}" not in printed:
                mismatches.append(f"VerifyAxioms.lean missing `#print axioms InducedAFK.{name}`")
        for name in sorted(hea_names):
            if f"HeawoodMod3.{name}" not in printed:
                mismatches.append(f"VerifyAxioms.lean missing `#print axioms HeawoodMod3.{name}`")

        # Check Appendix A reports exact line & declaration counts
        for expected_num, label_desc in [
            (ind_lines, f"InducedAFK.lean line count ({ind_lines})"),
            (len(ind_decls), f"InducedAFK.lean declaration count ({len(ind_decls)})"),
            (hea_lines, f"HeawoodMod3.lean line count ({hea_lines})"),
            (len(hea_decls), f"HeawoodMod3.lean declaration count ({len(hea_decls)})"),
        ]:
            if str(expected_num) not in tex_flat:
                mismatches.append(f"Appendix A missing exact {label_desc}")

        # Check Table 3 (tab:lean) declarations all exist verbatim in lean/*.lean
        try:
            tab3_block = extract_table_by_label(tex, "tab:lean")
            tab3_rows = parse_tabular_rows(tab3_block)
            table3_idents: Set[str] = set()
            for cells in tab3_rows:
                raw_id = clean_cell_text(cells[0])
                # Allow either bare name or `Namespace.name` or `/` separated pair
                for part in re.split(r"[/,]", raw_id):
                    ident = part.strip().split(".")[-1]
                    if not ident:
                        continue
                    table3_idents.add(ident)
                    if ident not in all_lean_names:
                        mismatches.append(f"Table 3 lists unknown Lean declaration `{ident}`")
            # Ensure key hardened declarations are documented in Table 3
            for must_have in [
                "betaBinomWeight_nonneg",
                "bipartite_induced_afk_exists",
                "bipartite_induced_afk_linear",
                "bipartite_induced_afk",
                "bipartite_induced_afk_symm",
                "bipartite_induced_afk_fintype",
                "bipartite_induced_afk_mod2",
                "davenport_vebk_slope_nonneg",
                "heawoodCompGraph_no_mod3_induced",
            ]:
                if must_have not in table3_idents:
                    mismatches.append(f"Table 3 omits required hardened Lean declaration `{must_have}`")
        except Exception as exc:
            mismatches.append(f"Table 3 check error: {exc}")

    # -----------------------------------------------------------------------
    # 6. BibTeX Citation Audit (\cite{...} vs paper/refs.bib)
    # -----------------------------------------------------------------------
    if not bib_path.exists():
        mismatches.append(f"Missing BibTeX file: {bib_path}")
    else:
        bib_text = bib_path.read_text(encoding="utf-8")
        bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_text))
        cited_keys: Set[str] = set()
        for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
            for k in m.group(1).split(","):
                k = k.strip()
                if k:
                    cited_keys.add(k)
        missing_bib = sorted(cited_keys - bib_keys)
        if missing_bib:
            mismatches.append(f"Undefined citation keys in .tex missing from refs.bib: {missing_bib}")
        if "McKay1981" in cited_keys:
            mismatches.append("Deprecated citation `McKay1981` is still cited in .tex!")
        if not cited_keys:
            mismatches.append("No \\cite{...} keys found in .tex!")

    return mismatches


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify Induced AFK tables, inline constants, Lean declarations, and citations.")
    parser.add_argument("--tex", default=None, help="Optional path to .tex file (defaults to paper/induced_afk_v2.tex or paper/induced_afk.tex)")
    args = parser.parse_args()

    tex_path = find_tex_path(args.tex)
    cert_path = BASE_DIR / "data" / "afk_cert_results.json"
    bib_path = BASE_DIR / "paper" / "refs.bib"
    lean_dir = BASE_DIR / "lean"

    mismatches = verify_all(tex_path, cert_path, bib_path, lean_dir)
    if mismatches:
        print(f"VERIFICATION FAILED: {len(mismatches)} mismatch(es) found against {tex_path.name}:")
        for i, msg in enumerate(mismatches, 1):
            print(f"  [{i}] {msg}")
        sys.exit(1)
    print(f"VERIFICATION PASSED: 0 mismatches across Tables 1-3, Fixed-p table, inline constants, Lean declarations, and refs.bib ({tex_path.name}).")
    sys.exit(0)


if __name__ == "__main__":
    main()
