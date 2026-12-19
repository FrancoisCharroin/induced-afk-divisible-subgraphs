# Induced Subgraphs with Degrees Divisible by $q$

**Author:** François Charroin (December 2026)

Companion repository for the manuscript *Induced subgraphs with degrees divisible by $q$: bipartite linear thresholds, large average degree, and $k$-partite hypergraphs* (`paper.pdf`), containing the LaTeX source, end-to-end Lean 4 formalization of Theorem 1, and independent Python certification scripts.

## Repository Contents

- `paper.pdf` — Compiled manuscript (15 pages).
- `paper/induced_afk.tex` — Complete LaTeX source.
- `lean/` — Lean 4 (`v4.33.1`, Mathlib `v4.33.1`) formalization of Theorem 1(a)–(b):
  - `lean/InducedAFK.lean` (1,257 lines, 34 declarations, 0 `sorry`, 0 custom axioms, 0 warnings)
  - `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`
- `scripts/` — Independent numerical and constructive certification scripts (`numpy`, `scipy`):
  - `scripts/lock_anti_referee.py` — Certifies Tables 1 and 2 (full mixed-degree general and bipartite configuration-model exponents, finite-$n$ factorial cross-checks, KL domination, fixed-$p$ DFT thresholds, hypergraph bounds, and KLST inversion).
  - `scripts/verify_induced_afk.py` — Cross-checks exact DFT vs. direct log-space binomial probabilities, optimizes fixed-$p$ thresholds, tests binary Davenport constants, and runs constructive bipartite MILP witness extraction.

## Main Results

Call a non-empty induced subgraph $F$ of a finite simple graph $G$ **non-trivially $0 \pmod q$** if $q \mid d_F(v)$ and $d_F(v) \ge q$ for every $v \in V(F)$. Let $D_{\mathrm{bip}}(q)$ denote the smallest integer $D$ forcing such an induced subgraph in every bipartite graph with $\delta(H) \ge D$, and let $M(q)$ denote the smallest average-degree threshold for general graphs. Set the unconditional Davenport slope $C_q := q - 1$ for prime powers $q$ (Olson) and $C_q := q \ln q$ for composite $q \ge 6$ (van Emde Boas–Kruyswijk, Meshulam).

1. **Theorem 1 (Bipartite Linear Induced AFK Theorem — formalized in Lean 4).**
   Let $H = (L, R)$ be a non-empty finite simple bipartite graph with $|L| \le |R|$ and $d_H(u) \ge \delta$ for all $u \in R$.
   - *(Existence)* If $\delta \ge 2 q^2 C_q$, then $H$ contains a non-trivial $0 \pmod q$ induced subgraph $F$; hence $D_{\mathrm{bip}}(q) \le \lceil 2 q^2 C_q \rceil$.
   - *(Linear order)* If $\delta \ge 4 q^2 C_q$, then $H$ contains such an $F$ with $|V(F)| \ge \frac{1 - 1/\sqrt{2}}{2q}|V(H)| + q$.
   - *(Sharpened finite constants)* Exact fixed-$p$ optimization yields $D_{\mathrm{bip}}(3) \le 20$, $D_{\mathrm{bip}}(4) \le 50$, $D_{\mathrm{bip}}(5) \le 97$, $D_{\mathrm{bip}}(6) \le 357$, $D_{\mathrm{bip}}(7) \le 256$, $D_{\mathrm{bip}}(8) \le 380$, $D_{\mathrm{bip}}(9) \le 546$, $D_{\mathrm{bip}}(10) \le 1{,}955$, $D_{\mathrm{bip}}(12) \le 3{,}807$, and $D_{\mathrm{bip}}(16) \le 3{,}980$.

2. **Theorem 2 (General Graph Induced AFK Theorem).**
   For every integer $q \ge 2$, $M(q) < \infty$: every finite simple graph $G$ with $d(G) \ge M(q)$ or $\chi(G) \ge M(q) + 1$ contains a non-trivial $0 \pmod q$ induced subgraph. Combining Theorem 1 with Kwan–Letzter–Sudakov–Tran (2020, Theorem 1.2) for $H = K_{q+1}$ yields $M(q) \le 2\exp(y_q \ln y_q)$, where $y_q := \max(e,\, 2 D_{\mathrm{bip}}(q)/c_{K_{q+1}})$.

3. **Theorem 3 (Superlinear Lower Bound).**
   For every integer $q \ge 3$,
   $$M(q) \ge D_{\mathrm{bip}}(q) \ge (1 - o(1))\,\frac{\sqrt{2\pi}}{e}\, q^{3/2} \approx 0.9221\, q^{3/2} \qquad (q \to \infty).$$
   For every $\eta \in (0, 1)$, sufficiently large $q$, and any integer $d \in \bigl[3q,\, (1 - \eta)\frac{\sqrt{2\pi}}{e} q^{3/2}\bigr]$ with $d \equiv \lfloor q/2 \rfloor \pmod q$, both $G_{n,d}$ and $B_{n,n,d}$ a.a.s. contain no non-trivial $0 \pmod q$ induced subgraph. Explicitly, $M(4) \ge D_{\mathrm{bip}}(4) \ge 7$ (pinning $D_{\mathrm{bip}}(4) \in [7, 50]$), $D_{\mathrm{bip}}(5) \ge 10$, $D_{\mathrm{bip}}(6) \ge 12$, $D_{\mathrm{bip}}(7) \ge 16$, $D_{\mathrm{bip}}(8) \ge 20$, and $D_{\mathrm{bip}}(16) \ge 57$.

4. **Theorem 4 ($k$-Partite $k$-Uniform Hypergraphs).**
   For integers $k \ge 3$, $q \ge 2$, and $\Delta \ge 1$, let $H = (V_1, \dots, V_k)$ be a $k$-partite $k$-uniform hypergraph with $|V_k| = \max_i |V_i|$ and $d_H(u) \ge D$ for all $u \in V_k$.
   - *(Linear)* If $\Delta_2(H) \le 1$ (or links $L_u$ are matchings) and $D \ge D_{\mathrm{lin}}(k, q) := \lceil k(k-1)^{k-1} q^k C_q^{k-1} \rceil$, then $H$ contains a non-empty induced $0 \pmod q$ subhypergraph with $\delta_1(F) \ge q$.
   - *(Bounded codegree)* If $\Delta_2(H) \le \Delta$ and $D \ge D_0(k, q, \Delta) = \max(32q(1 + (k-2)\Delta(\Delta-1)),\, 16(k-1)q^3 C_q)\cdot p_1^{-(k-2)}$ with $p_1 = \min(\frac{1}{2\Delta}, \frac{1}{4(k-1)q C_q})$, then $H$ contains such an $F$ of linear order $|V(F)| \ge \frac{13}{32kq}|V(H)| + (k - 1)\lceil q/\Delta \rceil$. Conversely, Proposition 5.1 shows that star links defeat independent vertex sampling.

## Certified Unconditional Bounds ($q = 2 \dots 16$)

| $q$ | Type | $C_q$ | Lower bound | Fixed-$p$ UB | $2q^2 C_q$ | Wang (2026)$^\dagger$ | Linear coeff. at $4q^2 C_q$ |
|---:|:---:|---:|---:|---:|---:|---:|---:|
| 2  | PP | 1.000  | 2  | 5\*   | 8     | —      | 0.07322 |
| 3  | PP | 2.000  | 4  | 20    | 36    | —      | 0.04882 |
| 4  | PP | 3.000  | 7  | 50    | 96    | —      | 0.03661 |
| 5  | PP | 4.000  | 10 | 97    | 200   | —      | 0.02929 |
| 6  | CP | 10.751 | 12 | 357   | 775   | 1,383  | 0.02441 |
| 7  | PP | 6.000  | 16 | 256   | 588   | —      | 0.02092 |
| 8  | PP | 7.000  | 20 | 380   | 896   | —      | 0.01831 |
| 9  | PP | 8.000  | 23 | 546   | 1,296 | —      | 0.01627 |
| 10 | CP | 23.026 | 28 | 1,955 | 4,606 | 6,400  | 0.01464 |
| 12 | CP | 29.819 | 36 | 3,807 | 8,588 | 11,060 | 0.01220 |
| 16 | PP | 15.000 | 57 | 3,980 | 7,680 | —      | 0.00915 |

*Notes:* PP = prime power ($C_q = q - 1$, Olson 1969); CP = composite ($C_q = q \ln q$, van Emde Boas–Kruyswijk 1969 / Meshulam 1990). \*For $q = 2$, a shortest cycle gives the exact threshold $D_{\mathrm{bip}}(2) = M(2) = 2$, while fixed-$p$ gives linear-size witnesses at $\delta \ge 5$. $^\dagger$Conditional bound $\lceil \frac{32}{5} q^3 \rceil$ from Wang's preprint (arXiv:2609.29878, Remark 1.2); all main theorems are unconditional.

## Verification

### Lean 4 Formalization (Theorem 1)

Requires [elan](https://github.com/leanprover/elan) (the toolchain `leanprover/lean4:v4.33.1` is pinned in `lean/lean-toolchain` and Mathlib `v4.33.1` in `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build InducedAFK
```

`InducedAFK.bipartite_induced_afk` compiles with 0 `sorry`, 0 custom axioms, and 0 warnings, depending only on `[propext, Classical.choice, Quot.sound]`.

### Python Numerical & Constructive Audit

Requires Python 3.10+ with `numpy` and `scipy`:

```bash
python scripts/lock_anti_referee.py
python scripts/verify_induced_afk.py
```

Both scripts run cleanly from the repository root and emit JSON certificates (`lock_anti_referee_results.json`, `verify_induced_afk_results.json`).

### Manuscript Compilation

```bash
cd paper
pdflatex induced_afk.tex
pdflatex induced_afk.tex
pdflatex induced_afk.tex
```

## Disclosure

The proof engineering, numerical certification, and Lean 4 formalization in this repository were developed with AI assistance; every mathematical proof in the manuscript was checked line by line, Theorem 1 is machine-checked end-to-end in Lean 4, and all finite constants are independently certified by the companion Python scripts.
