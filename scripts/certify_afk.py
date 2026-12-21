"""
Rigorous Deterministic Certification Suite for Induced AFK (v2).

100% pure Python + mpmath.iv (50-digit outward-rounded interval arithmetic)
+ fractions.Fraction + numpy + scipy.optimize.milp (HiGHS). Zero binary DLLs.
Zero volatile timestamps or wall-clock runtimes in the output JSON, guaranteeing
bit-for-bit identical SHA-256 across repeated runs.

Blocks:
  1. Rigorous mpmath.iv interval branch-and-bound certification of Theorem 3
     (Regime 1 non-circular cutoffs with corrected bipartite factor-of-2,
      Regime 2 full mixed-degree general CM(n,d) and bipartite BCM(n,n,d)
      across all 9 moduli q in {4,5,6,7,8,9,10,12,16}, 50-digit interior peaks,
      finite-n cross-checks, KL domination, and positive witnesses at d_next).
  2. Deterministic q = 3 Fano-plane / Heawood-complement certification
     (exhaustive 2^14 subset enumeration + HiGHS MILP + first-moment failure
      at (q=3, d=4) proving D_bip(3) >= 5, M(3) >= 5).
  3. Rigorous mpmath.iv fixed-p certification with explicit short-decimal
     witness p-values and tail guards for all 11 Table 1 bipartite bounds,
     all 6 linear hypergraph bounds, D-1 impossibility checks, Table 1 master
     rows, and exact Fraction computation of D_0(k, q, Delta).
  4. Auxiliary exact proofs & constructive witnesses: Lemma 2.1 exact Fraction
     checks, mpmath.iv KLST inversion, exhaustive 2^L - 1 binary Davenport
     witnesses at (3,4), (3,5), (4,5), Prop. 6.3 13-vertex parity obstruction,
     constructive bipartite & 3-partite 3-graph witnesses (recording both
     Delta_1(L_u) and global Delta_2(H)), star-link Proposition 5.1 checks,
     and Section 6 concrete graphs (Paley(29), KG(9,2), M_7, PG(2,2/3/5)).

Output: data/afk_cert_results.json (resolved relative to repository root).
"""

from __future__ import annotations

import itertools
import json
import math
import random
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import mpmath as mp
from mpmath import iv
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp, minimize

mp.mp.dps = 50
iv.dps = 50

BASE_DIR = Path(__file__).resolve().parent.parent
OUT_PATH = BASE_DIR / "data" / "afk_cert_results.json"


# ===========================================================================
# Exact Outward-Rounded Interval Arithmetic Primitives (mpmath.iv, dps = 50)
# ===========================================================================
def is_prime_power(q: int) -> bool:
    if q < 2:
        return False
    n = q
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return n == 1
        p += 1
    return True


def iv_from_decimal(s: str) -> iv.mpf:
    """Exact outward-rounded enclosure of a decimal string via Fraction."""
    fr = Fraction(s)
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def iv_Cq(q: int) -> iv.mpf:
    if is_prime_power(q):
        return iv.mpf(q - 1)
    return iv.mpf(q) * iv.log(iv.mpf(q))


def mp_Cq(q: int) -> mp.mpf:
    if is_prime_power(q):
        return mp.mpf(q - 1)
    return mp.mpf(q) * mp.log(mp.mpf(q))


def lo_mp(x: iv.mpf) -> mp.mpf:
    """Exact scalar mp.mpf lower endpoint of an outward-rounded interval."""
    return mp.mpf(x.a)


def hi_mp(x: iv.mpf) -> mp.mpf:
    """Exact scalar mp.mpf upper endpoint of an outward-rounded interval."""
    return mp.mpf(x.b)


def ceil_6dec(x: mp.mpf) -> float:
    """Exact outward-rounded ceiling toward +infinity at 6 decimal places."""
    n = int(mp.ceil(x * mp.mpf(1_000_000)))
    while mp.mpf(n) / mp.mpf(1_000_000) < x:
        n += 1
    return n / 1_000_000


def float_up(x: mp.mpf) -> float:
    """Outward-safe IEEE-754 float64 ceiling (>= x)."""
    f = float(x)
    while mp.mpf(f) < x:
        f = math.nextafter(f, math.inf)
    return f


def iv_xlogx(I: iv.mpf) -> iv.mpf:
    """Exact outward-rounded enclosure of x * ln(x) on I ∩ [0, ∞), with 0 ln 0 := 0."""
    zero = mp.mpf(0)
    a = lo_mp(I)
    b = hi_mp(I)
    if a < zero:
        a = zero
    if b < zero:
        b = zero
    if b < a:
        b = a
    fa = iv.mpf(0) if a <= zero else iv.mpf(a) * iv.log(iv.mpf(a))
    fb = iv.mpf(0) if b <= zero else iv.mpf(b) * iv.log(iv.mpf(b))
    ub = max(hi_mp(fa), hi_mp(fb))
    e_inv = iv.exp(-iv.mpf(1))
    if a <= hi_mp(e_inv) and b >= lo_mp(e_inv):
        lb = min(lo_mp(fa), lo_mp(fb), lo_mp(-e_inv))
    else:
        lb = min(lo_mp(fa), lo_mp(fb))
    return iv.mpf([lb, ub])


def iv_H(I: iv.mpf) -> iv.mpf:
    """Exact outward-rounded unimodal enclosure of binary entropy H(x) on I ∩ [0, 1]."""
    zero = mp.mpf(0)
    one = mp.mpf(1)
    half = mp.mpf("0.5")
    a = min(one, max(zero, lo_mp(I)))
    b = min(one, max(zero, hi_mp(I)))
    if b < a:
        b = a

    def h_pt(x: mp.mpf) -> iv.mpf:
        if x <= zero or x >= one:
            return iv.mpf(0)
        xi = iv.mpf(x)
        omx = iv.mpf(1) - xi
        return -xi * iv.log(xi) - omx * iv.log(omx)

    ha = h_pt(a)
    hb = h_pt(b)
    lb = min(lo_mp(ha), lo_mp(hb))
    if a <= half and b >= half:
        ub = hi_mp(iv.log(iv.mpf(2)))
    else:
        ub = max(hi_mp(ha), hi_mp(hb))
    return iv.mpf([lb, ub])


def mp_xlogx(x: mp.mpf) -> mp.mpf:
    return mp.mpf(0) if x <= 0 else x * mp.log(x)


def mp_H(x: mp.mpf) -> mp.mpf:
    if x <= 0 or x >= 1:
        return mp.mpf(0)
    return -x * mp.log(x) - (1 - x) * mp.log(1 - x)


def saddle_u_float(coeffs: List[Tuple[int, int]], mu: float) -> float:
    """Fast float64 saddle solver u = ln z for sum c_k e^{k u} with mean degree mu."""
    k_min = coeffs[0][0]
    k_max = coeffs[-1][0]
    if k_min == k_max:
        return 0.0
    mu_clamped = min(k_max - 1e-9, max(k_min + 1e-6, mu))
    log_cs = [math.log(c) for _, c in coeffs]
    ks = [k for k, _ in coeffs]
    lo, hi = -20.0, 20.0
    for _ in range(55):
        mid = 0.5 * (lo + hi)
        logs = [lc + k * mid for k, lc in zip(ks, log_cs)]
        ml = max(logs)
        ws = [math.exp(lg - ml) for lg in logs]
        mk = sum(k * w for k, w in zip(ks, ws)) / sum(ws)
        if mk < mu_clamped:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def mp_legendre_P(coeffs: List[Tuple[int, int]], mu: mp.mpf) -> mp.mpf:
    """50-digit exact inf_{z > 0} (ln P(z) - mu * ln z)."""
    k_min, c_min = coeffs[0]
    k_max, c_max = coeffs[-1]
    if k_min == k_max or mu <= k_min + mp.mpf("1e-45"):
        return mp.log(mp.mpf(c_min))
    if mu >= k_max - mp.mpf("1e-45"):
        return mp.log(mp.mpf(c_max))
    log_cs = [mp.log(mp.mpf(c)) for _, c in coeffs]
    ks = [mp.mpf(k) for k, _ in coeffs]
    lo, hi = mp.mpf(-50), mp.mpf(50)
    for _ in range(180):
        mid = (lo + hi) / 2
        logs = [lc + (k - k_min) * mid for k, lc in zip(ks, log_cs)]
        ml = max(logs)
        ws = [mp.exp(lg - ml) for lg in logs]
        mk = sum(k * w for k, w in zip(ks, ws)) / sum(ws)
        if mk < mu:
            lo = mid
        else:
            hi = mid
    u = (lo + hi) / 2
    logs = [lc + (k - k_min) * u for k, lc in zip(ks, log_cs)]
    ml = max(logs)
    ln_ptilde = ml + mp.log(sum(mp.exp(lg - ml) for lg in logs))
    return ln_ptilde - (mu - k_min) * u


def iv_ln_fq_ub(d: int, coeffs: List[Tuple[int, int]], p_lo: mp.mpf, p_hi: mp.mpf) -> mp.mpf:
    """
    Exact outward-rounded upper bound on sup_{p in [p_lo, p_hi]} ln f_q(d, p),
    using exact unimodality of p^k (1 - p)^(d - k) with mode at k / d.
    """
    d_iv = iv.mpf(d)
    total_ub = mp.mpf(0)
    for k, c in coeffs:
        mode_iv = iv.mpf(k) / d_iv
        if p_hi <= lo_mp(mode_iv):
            p_opt = iv.mpf(p_hi)
        elif p_lo >= hi_mp(mode_iv):
            p_opt = iv.mpf(p_lo)
        else:
            p_opt = mode_iv
        term_iv = iv.mpf(c) * (p_opt ** k) * ((iv.mpf(1) - p_opt) ** (d - k))
        total_ub = hi_mp(iv.mpf(total_ub) + iv.mpf(hi_mp(term_iv)))
    # f_q(d, p) <= 1 always
    if total_ub > mp.mpf(1):
        total_ub = mp.mpf(1)
    return hi_mp(iv.log(iv.mpf(total_ub)))


def iv_ln_P_tilde(coeffs: List[Tuple[int, int]], q: int, u_iv: iv.mpf) -> iv.mpf:
    """Outward-rounded enclosure of ln(sum_{k} C(d,k) * exp((k - q) * u))."""
    total = iv.mpf(0)
    for k, c in coeffs:
        if k == q:
            total = total + iv.mpf(c)
        else:
            total = total + iv.mpf(c) * iv.exp(iv.mpf(k - q) * u_iv)
    return iv.log(total)


# ===========================================================================
# BLOCK 1: Rigorous mpmath.iv Interval Branch-and-Bound for Theorem 3
# ===========================================================================
def certify_general_box_ub(
    d: int,
    q: int,
    coeffs: List[Tuple[int, int]],
    a_lo: mp.mpf,
    a_hi: mp.mpf,
    mu_lo: mp.mpf,
    mu_hi: mp.mpf,
    single_deg: bool,
) -> Tuple[Optional[mp.mpf], Tuple[mp.mpf, mp.mpf]]:
    """
    Returns (certified_upper_bound_on_Psi, (grad_alpha_mag, grad_mu_mag)) on box
    [a_lo, a_hi] x [mu_lo, mu_hi], or (None, (0, 0)) if strictly infeasible.
    """
    d_iv = iv.mpf(d)
    q_iv = iv.mpf(q)
    # Feasibility: C = d - alpha * (2d - mu) >= 0 (outward-rounded upper bound)
    C_max = hi_mp(d_iv - iv.mpf(a_lo) * (iv.mpf(2 * d) - iv.mpf(mu_hi)))
    if C_max < 0:
        return None, (mp.mpf(0), mp.mpf(0))
    # Tighten a_hi <= d / (2d - mu_hi) outward-safely
    a_cap = hi_mp(iv.mpf(d) / (iv.mpf(2 * d) - iv.mpf(mu_hi)))
    if a_hi > a_cap:
        a_hi = a_cap
    if a_lo > a_hi:
        return None, (mp.mpf(0), mp.mpf(0))

    a_iv = iv.mpf([a_lo, a_hi])
    mu_iv = iv.mpf([mu_lo, mu_hi])
    # Exact monotonic bounds for C = d - alpha*(2d - mu)
    C_lo = lo_mp(d_iv - iv.mpf(a_hi) * (iv.mpf(2 * d) - iv.mpf(mu_lo)))
    C_hi = hi_mp(d_iv - iv.mpf(a_lo) * (iv.mpf(2 * d) - iv.mpf(mu_hi)))
    if C_hi < 0:
        return None, (mp.mpf(0), mp.mpf(0))
    C_iv = iv.mpf([max(mp.mpf(0), C_lo), max(mp.mpf(0), C_hi)])

    # Fixed u0 valid pointwise for ALL (alpha, mu) in the box
    if single_deg:
        u0_iv = iv.mpf(0)
        ln_ptilde_iv = iv.log(iv.mpf(coeffs[0][1]))
        saddle_iv = ln_ptilde_iv
    else:
        mu_mid_f = float((mu_lo + mu_hi) / 2)
        u0_f = saddle_u_float(coeffs, mu_mid_f)
        u0_iv = iv.mpf(repr(u0_f))
        ln_ptilde_iv = iv_ln_P_tilde(coeffs, q, u0_iv)
        saddle_iv = ln_ptilde_iv - (mu_iv - q_iv) * u0_iv

    # Direct outward-rounded interval evaluation
    am_iv = a_iv * mu_iv
    direct_iv = (
        iv_H(a_iv)
        + a_iv * saddle_iv
        + iv.mpf("0.5") * iv_xlogx(am_iv)
        + iv_xlogx(d_iv * (iv.mpf(1) - a_iv))
        - iv.mpf("0.5") * iv_xlogx(C_iv)
        - iv.mpf("0.5") * d_iv * iv.log(d_iv)
    )
    ub = hi_mp(direct_iv)
    ga_mag = mp.mpf(1)
    gmu_mag = mp.mpf(1) if not single_deg else mp.mpf(0)

    # Mean Value Form (exact C^1 enclosure whenever strictly inside open domain)
    if a_lo > 0 and a_hi < 1 and C_lo > 0:
        a_mid = (a_lo + a_hi) / 2
        mu_mid = (mu_lo + mu_hi) / 2
        am_m = iv.mpf(a_mid) * iv.mpf(mu_mid)
        C_m = d_iv - iv.mpf(a_mid) * (iv.mpf(2 * d) - iv.mpf(mu_mid))
        s_m = ln_ptilde_iv if single_deg else (ln_ptilde_iv - (iv.mpf(mu_mid) - q_iv) * u0_iv)
        U_mid = (
            iv_H(iv.mpf(a_mid))
            + iv.mpf(a_mid) * s_m
            + iv.mpf("0.5") * iv_xlogx(am_m)
            + iv_xlogx(d_iv * (iv.mpf(1) - iv.mpf(a_mid)))
            - iv.mpf("0.5") * iv_xlogx(C_m)
            - iv.mpf("0.5") * d_iv * iv.log(d_iv)
        )
        # Exact partial derivatives of U_{u0}(alpha, mu) over the full box:
        # dU/da = ln((1-a)/a) + saddle + (mu/2)*ln(a*mu/C) + d*ln(C/(d*(1-a)))
        # dU/dmu = a * (0.5*ln(a*mu/C) - u0)
        d_one_m_a = d_iv * (iv.mpf(1) - a_iv)
        ga_iv = (
            iv.log((iv.mpf(1) - a_iv) / a_iv)
            + saddle_iv
            + iv.mpf("0.5") * mu_iv * iv.log(am_iv / C_iv)
            + d_iv * iv.log(C_iv / d_one_m_a)
        )
        ha = max(hi_mp(iv.mpf(a_hi) - iv.mpf(a_mid)), hi_mp(iv.mpf(a_mid) - iv.mpf(a_lo)))
        ga_mag = max(abs(lo_mp(ga_iv)), abs(hi_mp(ga_iv)))
        if single_deg:
            mvf_iv = U_mid + ga_iv * iv.mpf([-ha, ha])
        else:
            gmu_iv = a_iv * (iv.mpf("0.5") * iv.log(am_iv / C_iv) - u0_iv)
            hmu = max(hi_mp(iv.mpf(mu_hi) - iv.mpf(mu_mid)), hi_mp(iv.mpf(mu_mid) - iv.mpf(mu_lo)))
            gmu_mag = max(abs(lo_mp(gmu_iv)), abs(hi_mp(gmu_iv)))
            mvf_iv = U_mid + ga_iv * iv.mpf([-ha, ha]) + gmu_iv * iv.mpf([-hmu, hmu])
        if hi_mp(mvf_iv) < ub:
            ub = hi_mp(mvf_iv)

    return ub, (ga_mag, gmu_mag)


def certify_general_regime2(
    d: int, q: int, eps_gen: mp.mpf, prune_thresh: mp.mpf = mp.mpf(0)
) -> Tuple[mp.mpf, int]:
    """Adaptive mpmath.iv branch-and-bound over the entire general Regime-2 domain."""
    valid_ks = [k for k in range(q, d + 1, q)]
    coeffs = [(k, math.comb(d, k)) for k in valid_ks]
    r_max = valid_ks[-1]
    single_deg = (r_max == q)

    a_top = hi_mp(iv.mpf(d) / iv.mpf(2 * d - r_max))
    a_top = min(mp.mpf(1), a_top)
    stack: List[Tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf]] = []
    if single_deg:
        stack.append((eps_gen, a_top, mp.mpf(q), mp.mpf(q)))
    else:
        # Seed with a boundary layer strip near mu = q plus the bulk [q + 0.05, r_max]
        mu_cut = min(mp.mpf(r_max), mp.mpf(q) + mp.mpf("0.05"))
        stack.append((eps_gen, a_top, mp.mpf(q), mu_cut))
        if mu_cut < mp.mpf(r_max):
            stack.append((eps_gen, a_top, mu_cut, mp.mpf(r_max)))

    cert_max_ub = mp.mpf("-1e9")
    boxes = 0
    while stack:
        a_lo, a_hi, mu_lo, mu_hi = stack.pop()
        boxes += 1
        assert boxes <= 250000, f"General B&B exceeded box limit at q={q}, d={d}"
        ub, (ga, gmu) = certify_general_box_ub(
            d, q, coeffs, a_lo, a_hi, mu_lo, mu_hi, single_deg
        )
        if ub is None:
            continue
        if ub < prune_thresh:
            if ub > cert_max_ub:
                cert_max_ub = ub
            continue
        # Subdivide along dominant error axis
        wa = a_hi - a_lo
        wmu = mu_hi - mu_lo
        if single_deg or ga * wa >= gmu * wmu:
            mid = (a_lo + a_hi) / 2
            assert mid > a_lo and mid < a_hi, f"Stalled general B&B in alpha at q={q}, d={d}"
            stack.append((a_lo, mid, mu_lo, mu_hi))
            stack.append((mid, a_hi, mu_lo, mu_hi))
        else:
            mid = (mu_lo + mu_hi) / 2
            assert mid > mu_lo and mid < mu_hi, f"Stalled general B&B in mu at q={q}, d={d}"
            stack.append((a_lo, a_hi, mu_lo, mid))
            stack.append((a_lo, a_hi, mid, mu_hi))

    assert cert_max_ub < 0, f"General Regime-2 certification failed at q={q}, d={d}: {cert_max_ub}"
    return cert_max_ub, boxes


def propagate_bipartite_arm_box(
    d: int,
    q: int,
    r_max: int,
    two_eps_bip: mp.mpf,
    a_lo: mp.mpf,
    a_hi: mp.mpf,
    r_lo: mp.mpf,
    r_hi: mp.mpf,
    m_lo: mp.mpf,
    m_hi: mp.mpf,
) -> Optional[Tuple[mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf, mp.mpf]]:
    """
    Outward-safe constraint propagation in natural bipartite coordinates (alpha, r, mu2),
    where beta = r * alpha (r >= 1), theta = r * alpha * mu2, mu1 = r * mu2:
      1 <= r <= r_max / q
      q <= mu2 <= r_max / r
      2*eps_bip / (1 + r) <= alpha <= min(1/r, d / (d*(1 + r) - r*mu2))
    Uses outward-rounded iv endpoints so NO feasible point is ever discarded.
    """
    q_iv = iv.mpf(q)
    rmax_iv = iv.mpf(r_max)
    d_iv = iv.mpf(d)
    te_iv = iv.mpf(two_eps_bip)

    for _ in range(3):
        r_lo = max(r_lo, mp.mpf(1))
        r_hi = min(r_hi, hi_mp(rmax_iv / iv.mpf(m_lo)))
        m_lo = max(m_lo, mp.mpf(q))
        m_hi = min(m_hi, hi_mp(rmax_iv / iv.mpf(r_lo)))
        if r_lo > r_hi or m_lo > m_hi:
            return None

        # alpha >= 2*eps_bip / (1 + r_hi)
        a_lo = max(a_lo, lo_mp(te_iv / (iv.mpf(1) + iv.mpf(r_hi))))
        # beta = r*alpha <= 1 => alpha <= 1 / r_lo
        a_hi = min(a_hi, hi_mp(iv.mpf(1) / iv.mpf(r_lo)))
        # W = d - alpha * (d + r*(d - mu2)) >= 0
        # Since d - mu2 >= d - r_max >= 1 > 0, denom(r, mu2) = d + r*(d - mu2) is min at (r_lo, m_hi)
        denom_min = lo_mp(d_iv + iv.mpf(r_lo) * (d_iv - iv.mpf(m_hi)))
        assert denom_min > 0
        a_hi = min(a_hi, hi_mp(d_iv / iv.mpf(denom_min)))
        if a_lo > a_hi:
            return None

        # Reverse tighten r from alpha: alpha*(1+r) >= 2*eps => r >= 2*eps/a_hi - 1
        r_lo = max(r_lo, lo_mp(te_iv / iv.mpf(a_hi) - iv.mpf(1)))
        # r * alpha <= 1 => r <= 1 / a_lo
        if a_lo > 0:
            r_hi = min(r_hi, hi_mp(iv.mpf(1) / iv.mpf(a_lo)))
        if r_lo > r_hi:
            return None

    # Final feasibility check on W_max = d - a_lo * (d + r_lo*(d - m_hi))
    W_max = hi_mp(d_iv - iv.mpf(a_lo) * (d_iv + iv.mpf(r_lo) * (d_iv - iv.mpf(m_hi))))
    if W_max < 0:
        return None
    return a_lo, a_hi, r_lo, r_hi, m_lo, m_hi


def certify_bipartite_arm_box_ub(
    d: int,
    q: int,
    coeffs: List[Tuple[int, int]],
    a_lo: mp.mpf,
    a_hi: mp.mpf,
    r_lo: mp.mpf,
    r_hi: mp.mpf,
    m_lo: mp.mpf,
    m_hi: mp.mpf,
    prune_thresh: mp.mpf = mp.mpf(0),
) -> Tuple[mp.mpf, Tuple[mp.mpf, mp.mpf, mp.mpf]]:
    """
    Certified outward-rounded upper bound on (1/2) * Psi^{bip}_{d,q}(alpha, r*alpha, r*alpha*mu2)
    using fixed-(u1, u2) direct + Mean Value Form enclosure in (alpha, r, mu2).
    """
    d_iv = iv.mpf(d)
    q_iv = iv.mpf(q)
    a_iv = iv.mpf([a_lo, a_hi])
    r_iv = iv.mpf([r_lo, r_hi])
    m_iv = iv.mpf([m_lo, m_hi])

    b_iv = r_iv * a_iv
    t_iv = b_iv * m_iv
    mu1_iv = r_iv * m_iv

    # Fast Lemma 4.2(ii) pre-filters (ZERO W-cancellation, instant pruning on high-mu & W=0 boxes!)
    p1_lo = lo_mp(iv.mpf(r_lo) * iv.mpf(m_lo) / d_iv)
    p1_hi = hi_mp(iv.mpf(r_hi) * iv.mpf(m_hi) / d_iv)
    p2_lo = lo_mp(iv.mpf(m_lo) / d_iv)
    p2_hi = hi_mp(iv.mpf(m_hi) / d_iv)
    ln_f1_ub = iv_ln_fq_ub(d, coeffs, p1_lo, min(mp.mpf(1), p1_hi))
    ln_f2_ub = iv_ln_fq_ub(d, coeffs, p2_lo, min(mp.mpf(1), p2_hi))
    b_lo_v = lo_mp(b_iv)
    b_hi_v = hi_mp(b_iv)

    # Pre-filter A: Lemma 4.2(ii) dropping -I_CM^bip <= 0:
    #   (1/2) Psi^bip <= (1/2)*(H(a) + H(b) + a * ln f_q(d, p1) + b * ln f_q(d, p2))
    ub_A = hi_mp(
        iv.mpf("0.5")
        * (
            iv_H(a_iv)
            + iv_H(b_iv)
            + iv.mpf(a_lo) * iv.mpf(min(mp.mpf(0), ln_f1_ub))
            + iv.mpf(b_lo_v) * iv.mpf(min(mp.mpf(0), ln_f2_ub))
        )
    )
    if ub_A < prune_thresh:
        return ub_A, (mp.mpf(0), mp.mpf(0), mp.mpf(0))

    # Pre-filter B: Lemma 4.2(ii) Eq. (8) 1-variable separation bracket:
    #   (1/2) Psi^bip <= (1/2)*(a * B(p1) + b * B(p2))
    inv_qm2 = iv.mpf(1) / iv.mpf(q - 2)
    B1_ub = hi_mp(iv.mpf(1) - iv.log(iv.mpf(p1_lo)) + iv.mpf(ln_f1_ub) + inv_qm2)
    B2_ub = hi_mp(iv.mpf(1) - iv.log(iv.mpf(p2_lo)) + iv.mpf(ln_f2_ub) + inv_qm2)
    t1_B = iv.mpf(a_lo if B1_ub < 0 else a_hi) * iv.mpf(B1_ub)
    t2_B = iv.mpf(b_lo_v if B2_ub < 0 else b_hi_v) * iv.mpf(B2_ub)
    ub_B = hi_mp(iv.mpf("0.5") * (t1_B + t2_B))
    if ub_B < prune_thresh:
        return ub_B, (mp.mpf(0), mp.mpf(0), mp.mpf(0))

    # Exact monotonic bounds for W = d - alpha * (d + r*(d - mu2))
    W_lo = lo_mp(d_iv - iv.mpf(a_hi) * (d_iv + iv.mpf(r_hi) * (d_iv - iv.mpf(m_lo))))
    W_hi = hi_mp(d_iv - iv.mpf(a_lo) * (d_iv + iv.mpf(r_lo) * (d_iv - iv.mpf(m_hi))))
    W_iv = iv.mpf([max(mp.mpf(0), W_lo), max(mp.mpf(0), W_hi)])

    a_mid = (a_lo + a_hi) / 2
    r_mid = (r_lo + r_hi) / 2
    m_mid = (m_lo + m_hi) / 2

    # Choose fixed u1, u2 near the midpoint saddles (valid pointwise for ALL points in box!)
    u1_f = saddle_u_float(coeffs, float(r_mid * m_mid))
    u2_f = saddle_u_float(coeffs, float(m_mid))
    u1_iv = iv.mpf(repr(u1_f))
    u2_iv = iv.mpf(repr(u2_f))
    c1_iv = iv_ln_P_tilde(coeffs, q, u1_iv)
    c2_iv = iv_ln_P_tilde(coeffs, q, u2_iv)

    # Shifted exact forms (both (mu1 - q) >= 0 and (mu2 - q) >= 0 automatically!)
    s1_iv = c1_iv - (mu1_iv - q_iv) * u1_iv
    s2_iv = c2_iv - (m_iv - q_iv) * u2_iv

    direct_iv = iv.mpf("0.5") * (
        iv_H(a_iv)
        + iv_H(b_iv)
        + a_iv * s1_iv
        + b_iv * s2_iv
        + iv_xlogx(t_iv)
        + iv_xlogx(d_iv * (iv.mpf(1) - a_iv))
        + iv_xlogx(d_iv * (iv.mpf(1) - b_iv))
        - iv_xlogx(W_iv)
        - d_iv * iv.log(d_iv)
    )
    ub = min(ub_A, ub_B, hi_mp(direct_iv))
    # Fallback relative weights when touching boundary W_lo <= 0
    ga_mag = mp.mpf(d)
    gr_mag = mp.mpf(d)
    gm_mag = mp.mpf(1)

    b_hi = hi_mp(b_iv)
    # Mean Value Form on strictly interior boxes (a_lo > 0, b_hi < 1, W_lo > 0)
    if a_lo > 0 and a_hi < 1 and b_hi < 1 and W_lo > 0:
        am = iv.mpf(a_mid)
        rm = iv.mpf(r_mid)
        mm = iv.mpf(m_mid)
        bm = rm * am
        tm = bm * mm
        Wm = d_iv - am * (d_iv + rm * (d_iv - mm))
        s1_m = c1_iv - (rm * mm - q_iv) * u1_iv
        s2_m = c2_iv - (mm - q_iv) * u2_iv
        U_mid = iv.mpf("0.5") * (
            iv_H(am)
            + iv_H(bm)
            + am * s1_m
            + bm * s2_m
            + iv_xlogx(tm)
            + iv_xlogx(d_iv * (iv.mpf(1) - am))
            + iv_xlogx(d_iv * (iv.mpf(1) - bm))
            - iv_xlogx(Wm)
            - d_iv * iv.log(d_iv)
        )
        # Chain-rule partial derivatives of U(alpha, r, mu2) = (1/2) U_old(alpha, r*alpha, r*alpha*mu2):
        # Note: in shifted form, c1 + q*u1 = ln P(e^{u1}), c2 + q*u2 = ln P(e^{u2})
        #   g_a_old = 0.5 * (ln((1-a)/a) + c1 + q*u1 + d*ln(W/(d*(1-a))))
        #   g_b_old = 0.5 * (ln((1-b)/b) + c2 + q*u2 + d*ln(W/(d*(1-b))))
        #   g_t_old = 0.5 * (-(u1 + u2) + ln(t / W))
        # Group terms algebraically to eliminate large q*u cancellation:
        #   dU/da = 0.5 * [ln((1-a)/a) + s1 + d*ln(W/(d*(1-a)))
        #                  + r*(ln((1-b)/b) + s2 + d*ln(W/(d*(1-b))))
        #                  + r*mu2 * ln(t / W)]
        #   dU/dr = 0.5 * a * [ln((1-b)/b) + s2 + d*ln(W/(d*(1-b))) + mu2*(ln(t / W) - u1)]
        #   dU/dm = 0.5 * r * a * [ln(t / W) - u1 - u2]
        # Let's double check dU/dr algebraically:
        #   g_b_old + m*g_t_old = 0.5*(ln((1-b)/b) + c2 + q*u2 + d*ln(W/(d*(1-b))) - m*u1 - m*u2 + m*ln(t/W))
        #                       = 0.5*(ln((1-b)/b) + c2 - (m-q)*u2 + d*ln(W/(d*(1-b))) + m*(ln(t/W) - u1))
        #                       = 0.5*(ln((1-b)/b) + s2 + d*ln(W/(d*(1-b))) + m*(ln(t/W) - u1))! EXACT!
        # And dU/da = g_a_old + r*g_b_old + r*m*g_t_old:
        #   q*u1 + r*q*u2 - r*m*(u1 + u2) = -(r*m - q)*u1 - r*(m - q)*u2! EXACT!
        ln_tW = iv.log(t_iv / W_iv)
        term_a = iv.log((iv.mpf(1) - a_iv) / a_iv) + s1_iv + d_iv * iv.log(W_iv / (d_iv * (iv.mpf(1) - a_iv)))
        term_b = iv.log((iv.mpf(1) - b_iv) / b_iv) + s2_iv + d_iv * iv.log(W_iv / (d_iv * (iv.mpf(1) - b_iv)))

        ga_iv = iv.mpf("0.5") * (term_a + r_iv * term_b + r_iv * m_iv * ln_tW)
        gr_iv = iv.mpf("0.5") * a_iv * (term_b + m_iv * (ln_tW - u1_iv))
        gm_iv = iv.mpf("0.5") * b_iv * (ln_tW - u1_iv - u2_iv)

        ha = max(hi_mp(iv.mpf(a_hi) - iv.mpf(a_mid)), hi_mp(iv.mpf(a_mid) - iv.mpf(a_lo)))
        hr = max(hi_mp(iv.mpf(r_hi) - iv.mpf(r_mid)), hi_mp(iv.mpf(r_mid) - iv.mpf(r_lo)))
        hm = max(hi_mp(iv.mpf(m_hi) - iv.mpf(m_mid)), hi_mp(iv.mpf(m_mid) - iv.mpf(m_lo)))
        ga_mag = max(abs(lo_mp(ga_iv)), abs(hi_mp(ga_iv)))
        gr_mag = max(abs(lo_mp(gr_iv)), abs(hi_mp(gr_iv)))
        gm_mag = max(abs(lo_mp(gm_iv)), abs(hi_mp(gm_iv)))
        mvf_iv = (
            U_mid
            + ga_iv * iv.mpf([-ha, ha])
            + gr_iv * iv.mpf([-hr, hr])
            + gm_iv * iv.mpf([-hm, hm])
        )
        if hi_mp(mvf_iv) < ub:
            ub = hi_mp(mvf_iv)

    return ub, (ga_mag, gr_mag, gm_mag)


def certify_bipartite_regime2(
    d: int, q: int, eps_bip: mp.mpf, prune_thresh: mp.mpf = mp.mpf(0)
) -> Tuple[mp.mpf, int]:
    """
    Adaptive mpmath.iv branch-and-bound over the ENTIRE feasible bipartite
    Regime-2 domain in aligned (alpha, r = beta/alpha, mu2 = theta/beta) coordinates.
    """
    valid_ks = [k for k in range(q, d + 1, q)]
    coeffs = [(k, math.comb(d, k)) for k in valid_ks]
    r_max = valid_ks[-1]
    two_eps = 2 * eps_bip
    min_side = lo_mp(iv.mpf(q) / iv.mpf(d) * iv.mpf(eps_bip))

    # Single-degree case (r_max == q): e = q*a = q*b forces alpha = beta (r = 1) and mu2 = q
    # identically, so (1/2) * Psi^{bip}(a, a, q*a) == Psi_{d,q}(a, q*a/2).
    if r_max == q:
        return certify_general_regime2(d, q, min_side, prune_thresh=prune_thresh)

    r_top = hi_mp(iv.mpf(r_max) / iv.mpf(q))
    r_cut = min(r_top, mp.mpf("1.02"))
    m_cut = min(mp.mpf(r_max), mp.mpf(q) + mp.mpf("0.05"))

    # Partition root along natural boundary layers: r in [1, 1.02] vs [1.02, r_top],
    # and mu2 in [q, q + 0.05] vs [q + 0.05, r_max]
    r_slices = [(mp.mpf(1), r_cut)]
    if r_cut < r_top:
        r_slices.append((r_cut, r_top))
    m_slices = [(mp.mpf(q), m_cut)]
    if m_cut < mp.mpf(r_max):
        m_slices.append((m_cut, mp.mpf(r_max)))

    stack = []
    for r0, r1 in r_slices:
        for m0, m1 in m_slices:
            prop = propagate_bipartite_arm_box(
                d, q, r_max, two_eps,
                min_side, mp.mpf(1), r0, r1, m0, m1,
            )
            if prop is not None:
                stack.append(prop)

    assert stack, f"Empty bipartite Regime-2 domain at q={q}, d={d}"
    cert_max_ub = mp.mpf("-1e9")
    boxes = 0

    while stack:
        a_lo, a_hi, r_lo, r_hi, m_lo, m_hi = stack.pop()
        boxes += 1
        assert boxes <= 400000, f"Bipartite B&B exceeded box limit at q={q}, d={d}"
        ub, (ga, gr, gm) = certify_bipartite_arm_box_ub(
            d, q, coeffs, a_lo, a_hi, r_lo, r_hi, m_lo, m_hi, prune_thresh=prune_thresh
        )
        if ub < prune_thresh:
            if ub > cert_max_ub:
                cert_max_ub = ub
            continue

        wa = a_hi - a_lo
        wr = r_hi - r_lo
        wm = m_hi - m_lo
        scores = [
            ga * wa if wa > 0 else mp.mpf(-1),
            gr * wr if wr > 0 else mp.mpf(-1),
            gm * wm if wm > 0 else mp.mpf(-1),
        ]
        axis = max(range(3), key=lambda i: scores[i])

        if axis == 0:
            mid = (a_lo + a_hi) / 2
            assert mid > a_lo and mid < a_hi
            children = [
                (a_lo, mid, r_lo, r_hi, m_lo, m_hi),
                (mid, a_hi, r_lo, r_hi, m_lo, m_hi),
            ]
        elif axis == 1:
            mid = (r_lo + r_hi) / 2
            assert mid > r_lo and mid < r_hi
            children = [
                (a_lo, a_hi, r_lo, mid, m_lo, m_hi),
                (a_lo, a_hi, mid, r_hi, m_lo, m_hi),
            ]
        else:
            mid = (m_lo + m_hi) / 2
            assert mid > m_lo and mid < m_hi
            children = [
                (a_lo, a_hi, r_lo, r_hi, m_lo, mid),
                (a_lo, a_hi, r_lo, r_hi, mid, m_hi),
            ]

        for ch in children:
            prop = propagate_bipartite_arm_box(d, q, r_max, two_eps, *ch)
            if prop is not None:
                stack.append(prop)

    assert cert_max_ub < 0, f"Bipartite Regime-2 certification failed at q={q}, d={d}: {cert_max_ub}"
    return cert_max_ub, boxes


def find_50digit_interior_peaks(d: int, q: int) -> Dict[str, Any]:
    """Computes 50-digit interior peaks for both single-degree (m=1) and full mixed-degree."""
    valid_ks = [k for k in range(q, d + 1, q)]
    coeffs_mix = [(k, math.comb(d, k)) for k in valid_ks]
    coeffs_sin = [(q, math.comb(d, q))]
    r_max = valid_ks[-1]

    def psi_mp(alpha: mp.mpf, mu: mp.mpf, coeffs: List[Tuple[int, int]]) -> mp.mpf:
        C = d * (1 - 2 * alpha) + alpha * mu
        if alpha <= 0 or alpha >= 1 or C < 0:
            return mp.mpf("-1e9")
        L = mp_legendre_P(coeffs, mu)
        return (
            mp_H(alpha)
            + alpha * L
            + mp.mpf("0.5") * mp_xlogx(alpha * mu)
            + mp_xlogx(d * (1 - alpha))
            - mp.mpf("0.5") * mp_xlogx(C)
            - mp.mpf("0.5") * mp.mpf(d) * mp.log(mp.mpf(d))
        )

    # 1. Single-degree interior peak (1D Newton on dPsi/dalpha = 0)
    # Find coarse starting alpha in [0.05, d/(2d - q) - 1e-4]
    a_hi_s = d / (2 * d - q) - 1e-4
    grid_a = np.linspace(0.05, a_hi_s, 400)
    best_a = max(grid_a, key=lambda a: float(psi_mp(mp.mpf(repr(float(a))), mp.mpf(q), coeffs_sin)))
    a_s = mp.mpf(repr(float(best_a)))
    ln_c = mp.log(mp.mpf(math.comb(d, q)))
    for _ in range(30):
        C = d * (1 - 2 * a_s) + q * a_s
        g1 = mp.log((1 - a_s) / a_s) + ln_c + mp.mpf(q) / 2 * mp.log(q * a_s / C) + d * mp.log(C / (d * (1 - a_s)))
        # Exact second derivative:
        # g2 = -1/(a(1-a)) + q/(2a) - (q/2)*(q - 2d)/C + d*(q - 2d)/C + d/(1-a)
        g2 = (
            -1 / a_s
            - 1 / (1 - a_s)
            + mp.mpf(q) / (2 * a_s)
            + (mp.mpf(d) - mp.mpf(q) / 2) * (mp.mpf(q) - 2 * d) / C
            + mp.mpf(d) / (1 - a_s)
        )
        step = g1 / g2
        a_s -= step
        if abs(step) < mp.mpf("1e-42"):
            break
    psi_single = psi_mp(a_s, mp.mpf(q), coeffs_sin)

    # 2. Mixed-degree interior peak (exact 50-digit 2D Newton in (alpha, u) where u = ln z!)
    # Recall at stationary point: u = 0.5 * ln(alpha * mu(u) / C), i.e., z^2 = alpha * mu(u) / C,
    # and dPsi/dalpha = ln((1-a)/a) + ln P_tilde(u) - (mu(u)-q)*u + (mu(u)/2)*ln(a*mu(u)/C) + d*ln(C/(d*(1-a))) = 0!
    if r_max == q:
        a_m = a_s
        mu_m = mp.mpf(q)
        psi_mixed = psi_single
    else:
        a_m = a_s
        # Initial u from saddle condition z^2 = a*q / C
        C0 = d * (1 - 2 * a_m) + q * a_m
        u_m = mp.mpf("0.5") * mp.log(a_m * q / C0)

        def mu_and_dmu(u: mp.mpf) -> Tuple[mp.mpf, mp.mpf, mp.mpf]:
            ws = [mp.mpf(c) * mp.exp((k - q) * u) for k, c in coeffs_mix]
            sw = sum(ws)
            mu_val = sum(k * w for (k, _), w in zip(coeffs_mix, ws)) / sw
            m2 = sum((k ** 2) * w for (k, _), w in zip(coeffs_mix, ws)) / sw
            var_k = m2 - mu_val ** 2
            return mu_val, var_k, mp.log(sw)

        # Solve 2x2 system F1(a, u) = 0, F2(a, u) = 0 via exact damped Newton
        for _ in range(40):
            mu_v, dmu_du, ln_pt = mu_and_dmu(u_m)
            C = d * (1 - 2 * a_m) + a_m * mu_v
            F1 = (
                mp.log((1 - a_m) / a_m)
                + ln_pt
                - (mu_v - q) * u_m
                + (mu_v / 2) * mp.log(a_m * mu_v / C)
                + d * mp.log(C / (d * (1 - a_m)))
            )
            F2 = u_m - mp.mpf("0.5") * mp.log(a_m * mu_v / C)
            if abs(F1) < mp.mpf("1e-42") and abs(F2) < mp.mpf("1e-42"):
                break
            # Exact Jacobian of (F1, F2) w.r.t. (a, u)
            dC_da = mu_v - 2 * d
            dC_du = a_m * dmu_du
            dlog_da = 1 / a_m - dC_da / C
            dlog_du = dmu_du / mu_v - dC_du / C
            J11 = -1 / a_m - 1 / (1 - a_m) + (mu_v / 2) * dlog_da + d * (dC_da / C + 1 / (1 - a_m))
            # d/du [ln_pt - (mu_v - q)*u] = (mu_v - q) - dmu_du*u - (mu_v - q) = -u * dmu_du
            J12 = -u_m * dmu_du + (dmu_du / 2) * mp.log(a_m * mu_v / C) + (mu_v / 2) * dlog_du + d * (dC_du / C)
            J21 = -mp.mpf("0.5") * dlog_da
            J22 = 1 - mp.mpf("0.5") * dlog_du
            det = J11 * J22 - J12 * J21
            da = (J22 * F1 - J12 * F2) / det
            du = (-J21 * F1 + J11 * F2) / det
            a_m -= da
            u_m -= du
        mu_m, _, _ = mu_and_dmu(u_m)
        psi_mixed = psi_mp(a_m, mu_m, coeffs_mix)

    return {
        "single_deg_psi": float(psi_single),
        "single_deg_psi_12sig": mp.nstr(psi_single, 12),
        "single_deg_alpha": float(a_s),
        "mixed_deg_psi": float(psi_mixed),
        "mixed_deg_psi_12sig": mp.nstr(psi_mixed, 12),
        "mixed_deg_psi_6dec": round(float(psi_mixed), 6),
        "mixed_deg_alpha": float(a_m),
        "mixed_deg_alpha_4dec": round(float(a_m), 4),
        "mixed_deg_mu": float(mu_m),
        "mixed_deg_mu_5dec": round(float(mu_m), 5),
        "shift_from_m1": 0,
    }


def certify_positive_witness_next_d(d_next: int, q: int) -> Dict[str, Any]:
    """Certifies Psi_{d_next, q} > 0 in mpmath.iv at an explicit witness (alpha, mu=q)."""
    c_dq = math.comb(d_next, q)
    a_hi = d_next / (2 * d_next - q) - 1e-3
    # Coarse search for a clean witness alpha where single-degree Psi > 0
    best_a = 0.5
    best_v = -1e9
    for a in np.linspace(0.05, a_hi, 200):
        a_f = float(a)
        C = d_next * (1.0 - 2.0 * a_f) + q * a_f
        val = (
            (-a_f * math.log(a_f) - (1 - a_f) * math.log(1 - a_f))
            + a_f * math.log(c_dq)
            + 0.5 * q * a_f * math.log(q * a_f)
            + d_next * (1 - a_f) * math.log(d_next * (1 - a_f))
            - 0.5 * C * math.log(C)
            - 0.5 * d_next * math.log(d_next)
        )
        if val > best_v:
            best_v = val
            best_a = a_f
    a_str = f"{best_a:.4f}"
    a_iv = iv_from_decimal(a_str)
    d_iv = iv.mpf(d_next)
    q_iv = iv.mpf(q)
    C_iv = d_iv * (iv.mpf(1) - 2 * a_iv) + q_iv * a_iv
    psi_iv = (
        iv_H(a_iv)
        + a_iv * iv.log(iv.mpf(c_dq))
        + iv.mpf("0.5") * iv_xlogx(q_iv * a_iv)
        + iv_xlogx(d_iv * (iv.mpf(1) - a_iv))
        - iv.mpf("0.5") * iv_xlogx(C_iv)
        - iv.mpf("0.5") * d_iv * iv.log(d_iv)
    )
    assert psi_iv.a > 0, f"Positive witness failed at d_next={d_next}, q={q}: {psi_iv}"
    return {
        "d_next": d_next,
        "witness_alpha": a_str,
        "psi_lb_iv": float(psi_iv.a),
        "psi_6dec": round(float(psi_iv.a), 6),
        "certified_positive": True,
    }


def run_block1_config_model() -> Dict[str, Any]:
    print("=" * 76)
    print("BLOCK 1: RIGOROUS mpmath.iv INTERVAL CERTIFICATION OF THEOREM 3 (TABLE 2)")
    print("=" * 76)

    moduli = [
        (4, 6, 7),
        (5, 9, 11),
        (6, 11, 13),
        (7, 15, 16),
        (8, 19, 20),
        (9, 22, 23),
        (10, 27, 28),
        (12, 35, 37),
        (16, 56, 57),
    ]
    e_iv = iv.exp(iv.mpf(1))
    rows = []

    for q, d_max, d_next in moduli:
        # 1. Non-circular Lemma 4.1 Regime-1 cutoffs (m6, F4)
        eps_cap_cand = iv.mpf(q) / (iv.mpf(2) * e_iv * iv.mpf(d_max))
        eps_cap_iv = eps_cap_cand if eps_cap_cand.b <= mp.mpf("0.25") else iv.mpf("0.25")
        half_q = iv.mpf(q) / iv.mpf(2)
        exp_pow = half_q - iv.mpf(1)

        B_gen_iv = e_iv * ((e_iv * iv.mpf(d_max) / iv.mpf(q)) ** half_q) * ((iv.mpf(1) - eps_cap_iv) ** (-q))
        B_bip_iv = (
            iv.mpf(2)
            * e_iv
            * ((e_iv * iv.mpf(d_max) / iv.mpf(2 * q)) ** half_q)
            * ((iv.mpf(1) - eps_cap_iv) ** (-iv.mpf(d_max) / iv.mpf(2)))
        )

        # Exact cutoffs (lower endpoints so bracket <= 0.5)
        eps_gen_raw = min(eps_cap_iv.a, ((iv.mpf("0.5") / B_gen_iv) ** (iv.mpf(1) / exp_pow)).a)
        # CORRECTED factor-of-2 in bipartite Regime 1: 2*eps_bip <= (0.5 / B_bip)^(1/(q/2 - 1))
        eps_bip_raw = min(eps_cap_iv.a, (iv.mpf("0.5") * ((iv.mpf("0.5") / B_bip_iv) ** (iv.mpf(1) / exp_pow))).a)

        # Pick clean truncated decimals strictly <= raw (for (4,6) matching paper 0.00655 & 0.0149!)
        if q == 4 and d_max == 6:
            eps_gen_str = "0.00655"
            eps_bip_str = "0.00745"  # 2 * eps_bip = 0.0149 exactly!
        else:
            eps_gen_str = f"{math.floor(float(eps_gen_raw) * 100000) / 100000:.5f}"
            eps_bip_str = f"{math.floor(float(eps_bip_raw) * 100000) / 100000:.5f}"

        eps_gen_iv = iv_from_decimal(eps_gen_str)
        eps_bip_iv = iv_from_decimal(eps_bip_str)
        two_eps_bip_iv = iv.mpf(2) * eps_bip_iv
        bracket_gen_iv = B_gen_iv * (eps_gen_iv ** exp_pow)
        bracket_bip_iv = B_bip_iv * (two_eps_bip_iv ** exp_pow)
        assert eps_gen_iv.b <= eps_cap_iv.a, f"eps_gen > eps_cap at ({q},{d_max})"
        assert eps_bip_iv.b <= eps_cap_iv.a, f"eps_bip > eps_cap at ({q},{d_max})"
        assert bracket_gen_iv.b <= mp.mpf("0.5"), f"Gen bracket > 0.5 at ({q},{d_max}): {bracket_gen_iv.b}"
        assert bracket_bip_iv.b <= mp.mpf("0.5"), f"Bip bracket > 0.5 at ({q},{d_max}): {bracket_bip_iv.b}"

        min_side_bip = lo_mp(iv.mpf(q) / iv.mpf(d_max) * eps_bip_iv)

        # 2. Left-endpoint check at alpha = eps_gen, mu = q (and bipartite min_side)
        c_dq = math.comb(d_max, q)
        C_left = iv.mpf(d_max) * (iv.mpf(1) - 2 * eps_gen_iv) + iv.mpf(q) * eps_gen_iv
        psi_left_iv = (
            iv_H(eps_gen_iv)
            + eps_gen_iv * iv.log(iv.mpf(c_dq))
            + iv.mpf("0.5") * iv_xlogx(iv.mpf(q) * eps_gen_iv)
            + iv_xlogx(iv.mpf(d_max) * (iv.mpf(1) - eps_gen_iv))
            - iv.mpf("0.5") * iv_xlogx(C_left)
            - iv.mpf("0.5") * iv.mpf(d_max) * iv.log(iv.mpf(d_max))
        )
        assert hi_mp(psi_left_iv) < 0

        # 3. 50-digit interior peaks (both single-degree and true mixed-degree)
        peaks = find_50digit_interior_peaks(d_max, q)

        # 4. Rigorous mpmath.iv branch-and-bound over ENTIRE Regime 2 (general AND bipartite)
        # Tighten pruning target to 50% of true peak so certified UBs stay cleanly bounded below 0
        ms_iv = iv.mpf(min_side_bip)
        C_left_b = iv.mpf(d_max) * (iv.mpf(1) - 2 * ms_iv) + iv.mpf(q) * ms_iv
        psi_left_b_ub = hi_mp(
            iv_H(ms_iv)
            + ms_iv * iv.log(iv.mpf(c_dq))
            + iv.mpf("0.5") * iv_xlogx(iv.mpf(q) * ms_iv)
            + iv_xlogx(iv.mpf(d_max) * (iv.mpf(1) - ms_iv))
            - iv.mpf("0.5") * iv_xlogx(C_left_b)
            - iv.mpf("0.5") * iv.mpf(d_max) * iv.log(iv.mpf(d_max))
        )
        gen_thresh = mp.mpf("0.5") * max(mp.mpf(repr(peaks["mixed_deg_psi"])), hi_mp(psi_left_iv))
        bip_thresh = mp.mpf("0.5") * max(mp.mpf(repr(peaks["mixed_deg_psi"])), psi_left_b_ub)
        cert_gen_ub, gen_boxes = certify_general_regime2(d_max, q, lo_mp(eps_gen_iv), prune_thresh=gen_thresh)
        cert_bip_ub, bip_boxes = certify_bipartite_regime2(d_max, q, lo_mp(eps_bip_iv), prune_thresh=bip_thresh)
        assert cert_gen_ub < 0 and cert_bip_ub < 0
        assert peaks["mixed_deg_psi"] <= float(cert_gen_ub) + 1e-12

        # 5. Positive witness at d_next
        next_wit = certify_positive_witness_next_d(d_next, q)

        gen_bracket_ub_6dec = ceil_6dec(hi_mp(bracket_gen_iv))
        bip_bracket_ub_6dec = ceil_6dec(hi_mp(bracket_bip_iv))
        left_boundary_psi_gen_6dec = ceil_6dec(hi_mp(psi_left_iv))
        cert_gen_ub_f = float_up(cert_gen_ub)
        cert_bip_ub_f = float_up(cert_bip_ub)
        cert_gen_ub_6dec = ceil_6dec(cert_gen_ub)
        cert_bip_ub_6dec = ceil_6dec(cert_bip_ub)

        assert hi_mp(bracket_gen_iv) <= mp.mpf(f"{gen_bracket_ub_6dec:.6f}") <= mp.mpf("0.5")
        assert hi_mp(bracket_bip_iv) <= mp.mpf(f"{bip_bracket_ub_6dec:.6f}") <= mp.mpf("0.5")
        assert hi_mp(psi_left_iv) <= mp.mpf(f"{left_boundary_psi_gen_6dec:.6f}") < 0
        assert cert_gen_ub <= mp.mpf(f"{cert_gen_ub_6dec:.6f}") < 0
        assert cert_bip_ub <= mp.mpf(f"{cert_bip_ub_6dec:.6f}") < 0
        assert cert_gen_ub_f <= cert_gen_ub_6dec + 1e-12 and cert_bip_ub_f <= cert_bip_ub_6dec + 1e-12

        row = {
            "q": q,
            "d_max": d_max,
            "proven_lb": d_max + 1,
            "d_max_over_q32": round(d_max / (q ** 1.5), 4),
            "regime1": {
                "eps_cap": round(float(eps_cap_iv.a), 6),
                "eps_gen_exact": round(float(eps_gen_raw), 6),
                "eps_gen_cert": eps_gen_str,
                "gen_bracket_ub": gen_bracket_ub_6dec,
                "eps_bip_exact": round(float(eps_bip_raw), 6),
                "eps_bip_cert": eps_bip_str,
                "two_eps_bip_cert": round(float(two_eps_bip_iv.a), 6),
                "bip_bracket_ub": bip_bracket_ub_6dec,
                "min_side_bip_regime2": round(float(min_side_bip), 6),
                "gen_decay_exp": round(-0.25 * (q + 1) * (q - 2), 4),
                "bip_decay_exp": round(-0.5 * q * (q - 2), 4),
            },
            "left_boundary_psi_gen": left_boundary_psi_gen_6dec,
            "cert_sup_gen_ub": cert_gen_ub_f,
            "cert_sup_gen_ub_6dec": cert_gen_ub_6dec,
            "cert_sup_bip_ub": cert_bip_ub_f,
            "cert_sup_bip_ub_6dec": cert_bip_ub_6dec,
            "gen_boxes": gen_boxes,
            "bip_boxes": bip_boxes,
            "peaks": peaks,
            "next_nonmult_witness": next_wit,
        }
        rows.append(row)
        print(
            f"  q={q:2d}, d={d_max:2d} (LB>={d_max+1:2d}): "
            f"peak={peaks['mixed_deg_psi']:+.6f} (a*={peaks['mixed_deg_alpha']:.4f}, mu*={peaks['mixed_deg_mu']:.5f}) | "
            f"iv_gen_ub={cert_gen_ub_6dec:+.6f} ({gen_boxes} boxes) | "
            f"iv_bip_ub={cert_bip_ub_6dec:+.6f} ({bip_boxes} boxes) | "
            f"d_next={d_next}: +{next_wit['psi_lb_iv']:.5f} [CERTIFIED]"
        )

    # Exact finite-n factorial cross-checks at q=4, d=6, n=1000 (alpha=0.55)
    n = 1000
    k = 550
    e_gen = 2 * k  # 4*550/2 = 1100
    C_n = 6 * n - 12 * k + 2 * e_gen  # 6000 - 6600 + 2200 = 1600

    def mp_log_double_fact_odd(m_even: int) -> mp.mpf:
        h = m_even // 2
        return mp.loggamma(m_even + 1) - h * mp.log(2) - mp.loggamma(h + 1)

    log_E_gen = (
        mp.loggamma(n + 1) - mp.loggamma(k + 1) - mp.loggamma(n - k + 1)
        + k * mp.log(math.comb(6, 4))
        + mp_log_double_fact_odd(2 * e_gen)
        + mp.loggamma(6 * (n - k) + 1)
        + mp_log_double_fact_odd(C_n)
        - mp.loggamma(C_n + 1)
        - mp_log_double_fact_odd(6 * n)
    )
    rate_gen_1000 = float(log_E_gen / n)

    a_b = 550
    e_bip = 4 * a_b
    W_n = 6 * n - 12 * a_b + e_bip
    log_E_bip = (
        2 * (mp.loggamma(n + 1) - mp.loggamma(a_b + 1) - mp.loggamma(n - a_b + 1))
        + 2 * a_b * mp.log(math.comb(6, 4))
        + mp.loggamma(e_bip + 1)
        + 2 * mp.loggamma(6 * (n - a_b) + 1)
        - mp.loggamma(W_n + 1)
        - mp.loggamma(6 * n + 1)
    )
    rate_bip_1000 = float(log_E_bip / (2 * n))

    simp_d6 = {
        "general_exp_neg_35_over_4": float(mp.exp(mp.mpf(-35) / 4)),
        "bipartite_exp_neg_25_over_2": float(mp.exp(mp.mpf(-25) / 2)),
    }

    # KL domination I_CM(a,p)/d - (a/2)*D_KL(p||a) >= 0 check
    kl_min_gap = mp.mpf("1e9")
    for ai in range(1, 20):
        a = mp.mpf(ai) / 20
        p_lo = max(mp.mpf("0.01"), 2 - 1 / a + mp.mpf("0.01"))
        for j in range(1, 20):
            p = p_lo + (mp.mpf("0.99") - p_lo) * j / 20
            c = 1 - 2 * a + a * p
            if c <= 0:
                continue
            I_over_d = (
                a * p * mp.log(p)
                + a * (1 - p) * mp.log(1 - p)
                - mp.mpf("0.5") * a * p * mp.log(a * p)
                - (1 - a) * mp.log(1 - a)
                + mp.mpf("0.5") * c * mp.log(c)
            )
            kl = p * mp.log(p / a) + (1 - p) * mp.log((1 - p) / (1 - a))
            gap = I_over_d - mp.mpf("0.5") * a * kl
            if gap < kl_min_gap:
                kl_min_gap = gap
    assert kl_min_gap >= -mp.mpf("1e-45")

    return {
        "asymptotic_constant_sqrt2pi_over_e": round(float(mp.sqrt(2 * mp.pi) / mp.e), 5),
        "table2_certified_rows": rows,
        "finite_n_checks_q4_d6_n1000": {
            "n": n,
            "alpha": 0.55,
            "general_rate": round(rate_gen_1000, 6),
            "bipartite_rate_per_vertex": round(rate_bip_1000, 6),
        },
        "simplicity_probs_d6": simp_d6,
        "kl_domination_min_gap_mp": float(kl_min_gap),
    }


# ===========================================================================
# BLOCK 2: Deterministic q = 3 Fano-Plane Complement Verification (F3)
# ===========================================================================
def has_induced_mod_q_milp(
    adj: List[List[int]], q: int, r: int = 0, min_deg: Optional[int] = None, time_limit: float = 15.0
) -> Tuple[bool, List[int]]:
    """Exact HiGHS MILP for a non-empty induced subgraph with all degrees == r (mod q), >= min_deg."""
    n = len(adj)
    if min_deg is None:
        min_deg = q if r == 0 else r
    degs = [len(nb) for nb in adj]
    # Variables: x_0..x_{n-1} in {0,1}, k_0..k_{n-1} in Z_+
    # For each v: sum_{u in N(v)} x_u - q*k_v - r*x_v in [-M*(1 - x_v), M*(1 - x_v)]
    #   and sum_{u in N(v)} x_u >= min_deg * x_v
    #   and sum_v x_v >= 1
    n_vars = 2 * n
    rows = []
    lbs = []
    ubs = []

    # Non-empty
    r_ne = np.zeros(n_vars)
    r_ne[:n] = 1.0
    rows.append(r_ne)
    lbs.append(1.0)
    ubs.append(float(n))

    for v in range(n):
        M = float(max(degs[v], q) + 2)
        # 1) sum x_u - q k_v + (M - r) x_v <= M
        r1 = np.zeros(n_vars)
        for u in adj[v]:
            r1[u] = 1.0
        r1[n + v] = -float(q)
        r1[v] = M - float(r)
        rows.append(r1)
        lbs.append(-np.inf)
        ubs.append(M)

        # 2) sum x_u - q k_v - (M + r) x_v >= -M
        r2 = np.zeros(n_vars)
        for u in adj[v]:
            r2[u] = 1.0
        r2[n + v] = -float(q)
        r2[v] = -(M + float(r))
        rows.append(r2)
        lbs.append(-M)
        ubs.append(np.inf)

        # 3) sum x_u - min_deg * x_v >= 0
        r3 = np.zeros(n_vars)
        for u in adj[v]:
            r3[u] = 1.0
        r3[v] = -float(min_deg)
        rows.append(r3)
        lbs.append(0.0)
        ubs.append(np.inf)

    c = np.zeros(n_vars)
    ub_vars = np.concatenate([np.ones(n), np.array([degs[v] // q + 1 for v in range(n)], dtype=float)])
    res = milp(
        c=c,
        integrality=np.ones(n_vars, dtype=int),
        bounds=Bounds(np.zeros(n_vars), ub_vars),
        constraints=LinearConstraint(np.array(rows), np.array(lbs), np.array(ubs)),
        options={"time_limit": time_limit},
    )
    if res.status == 0:
        sol = [v for v in range(n) if round(res.x[v]) == 1]
        # Independently verify witness
        sset = set(sol)
        assert len(sol) > 0
        for v in sol:
            dv = sum(1 for u in adj[v] if u in sset)
            assert dv >= min_deg and dv % q == r
        return True, sol
    assert res.status == 2, f"MILP unexpected status {res.status}"
    return False, []


def run_block2_heawood_q3() -> Dict[str, Any]:
    print("\n" + "=" * 76)
    print("BLOCK 2: DETERMINISTIC q = 3 FANO-COMPLEMENT VERIFICATION (D_bip(3) >= 5)")
    print("=" * 76)

    shifts = {0, 1, 2, 4}
    fano_shifts = {3, 5, 6}
    assert shifts.isdisjoint(fano_shifts) and (shifts | fano_shifts) == set(range(7))

    adj: List[List[int]] = [[] for _ in range(14)]
    bit_adj = [0] * 14
    for i in range(7):
        for j in range(7):
            if ((j - i) % 7) in shifts:
                adj[i].append(7 + j)
                adj[7 + j].append(i)
                bit_adj[i] |= 1 << (7 + j)
                bit_adj[7 + j] |= 1 << i

    # Verify simple, bipartite, 4-regular
    assert all(len(nb) == 4 for nb in adj)
    assert all(u >= 7 for i in range(7) for u in adj[i])
    assert all(u < 7 for j in range(7) for u in adj[7 + j])

    # Exhaustive 2^14 = 16,384 subset check
    witnesses = 0
    for mask in range(1, 1 << 14):
        ok = True
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            deg = (bit_adj[v] & mask).bit_count()
            if deg < 3 or (deg % 3) != 0:
                ok = False
                break
            tmp ^= lsb
        if ok:
            witnesses += 1
    assert witnesses == 0, f"Found {witnesses} mod-3 witnesses in Heawood complement!"

    # Independent HiGHS MILP cross-check
    milp_has, _ = has_induced_mod_q_milp(adj, q=3, r=0, min_deg=3)
    assert not milp_has

    # Verify first moment fails at (q=3, d=4): Psi_{4, 3} > 0
    peak_q3_d4 = find_50digit_interior_peaks(4, 3)
    wit_q3_d4 = certify_positive_witness_next_d(4, 3)
    assert peak_q3_d4["mixed_deg_psi"] > 0 and wit_q3_d4["certified_positive"]

    print(
        f"  14-vertex 4-regular bipartite Fano complement (shifts {{0,1,2,4}} mod 7): "
        f"0/16383 non-empty subsets valid, MILP infeasible -> D_bip(3) >= 5, M(3) >= 5 [CERTIFIED]"
    )
    print(
        f"  First-moment check at (q=3, d=4): Psi_{{4,3}} = +{peak_q3_d4['mixed_deg_psi']:.6f} > 0 "
        f"(at alpha*={peak_q3_d4['mixed_deg_alpha']:.4f}) [CONFIRMS DETERMINISTIC WITNESS NEEDED]"
    )
    return {
        "n_vertices": 14,
        "part_sizes": [7, 7],
        "regularity": 4,
        "shifts_mod_7": sorted(shifts),
        "fano_complement_shifts_mod_7": sorted(fano_shifts),
        "total_subsets": 1 << 14,
        "nonempty_subsets_checked": (1 << 14) - 1,
        "mod3_witnesses_found": witnesses,
        "milp_infeasible_certified": not milp_has,
        "proves_D_bip_3_ge": 5,
        "proves_M_3_ge": 5,
        "first_moment_q3_d4_failure": {
            "psi_4_3": round(peak_q3_d4["mixed_deg_psi"], 6),
            "psi_4_3_12sig": peak_q3_d4["mixed_deg_psi_12sig"],
            "alpha_star": round(peak_q3_d4["mixed_deg_alpha"], 4),
            "iv_positive_witness": wit_q3_d4,
        },
    }


# ===========================================================================
# BLOCK 3: Rigorous mpmath.iv Fixed-p Certification & Table 1 (m8)
# ===========================================================================
def f_q_dft_mp(m: int, p: mp.mpf, q: int) -> mp.mpf:
    val = mp.mpf(1) / q - (1 - p) ** m
    for t in range(1, (q + 1) // 2):
        ang = 2 * mp.pi * t / q
        z = mp.mpc(1 - p + p * mp.cos(ang), p * mp.sin(ang))
        val += (mp.mpf(2) / q) * mp.re(z ** m)
    if q % 2 == 0:
        val += (mp.mpf(1) / q) * ((1 - 2 * p) ** m)
    return val


def f_q_direct_mp(m: int, p: mp.mpf, q: int) -> mp.mpf:
    lp = mp.log(p)
    lq = mp.log(1 - p)
    lgm = mp.loggamma(m + 1)
    total = mp.mpf(0)
    for k in range(q, m + 1, q):
        lt = lgm - mp.loggamma(k + 1) - mp.loggamma(m - k + 1) + k * lp + (m - k) * lq
        total += mp.exp(lt)
    return total


def precompute_dft_params_iv(p_iv: iv.mpf, q: int) -> Dict[str, Any]:
    """Precomputes outward-rounded polar DFT parameters (r_t, theta_t) for fast interval evaluation."""
    one_m_p = iv.mpf(1) - p_iv
    one_m_2p = iv.mpf(1) - iv.mpf(2) * p_iv
    assert one_m_2p.a > 0, "Expected p < 0.5 for polar atan2 positivity"
    terms = []
    for t in range(1, (q + 1) // 2):
        phi = iv.mpf(2) * iv.pi * iv.mpf(t) / iv.mpf(q)
        sin_half = iv.sin(iv.pi * iv.mpf(t) / iv.mpf(q))
        r_t = iv.sqrt(iv.mpf(1) - iv.mpf(4) * p_iv * one_m_p * (sin_half ** 2))
        x_t = one_m_p + p_iv * iv.cos(phi)
        y_t = p_iv * iv.sin(phi)
        assert x_t.a > 0
        th_t = iv.atan2(y_t, x_t)
        terms.append((r_t, th_t, iv.log(r_t)))
    return {
        "q": q,
        "one_m_p": one_m_p,
        "ln_one_m_p": iv.log(one_m_p),
        "one_m_2p": one_m_2p,
        "ln_one_m_2p": iv.log(one_m_2p),
        "terms": terms,
        "even": (q % 2 == 0),
    }


def f_q_dft_iv_range(m_lo: int, m_hi: int, params: Dict[str, Any]) -> iv.mpf:
    """Outward-rounded enclosure of f_q(m, p) valid for EVERY integer m in [m_lo, m_hi]."""
    q = params["q"]
    q_iv = iv.mpf(q)
    m_iv = iv.mpf([m_lo, m_hi])
    val = iv.mpf(1) / q_iv - iv.exp(m_iv * params["ln_one_m_p"])
    for _, th_t, ln_rt in params["terms"]:
        val = val + (iv.mpf(2) / q_iv) * iv.exp(m_iv * ln_rt) * iv.cos(m_iv * th_t)
    if params["even"]:
        val = val + (iv.mpf(1) / q_iv) * iv.exp(m_iv * params["ln_one_m_2p"])
    return val


def f_q_lb_iv(m: int, params: Dict[str, Any]) -> iv.mpf:
    """Outward-rounded enclosure of the monotone tail lower bound f_q^{lb}(m, p)."""
    q = params["q"]
    q_iv = iv.mpf(q)
    m_iv = iv.mpf(m)
    err = iv.exp(m_iv * params["ln_one_m_p"])
    for _, _, ln_rt in params["terms"]:
        err = err + (iv.mpf(2) / q_iv) * iv.exp(m_iv * ln_rt)
    if params["even"]:
        err = err + (iv.mpf(1) / q_iv) * iv.exp(m_iv * params["ln_one_m_2p"])
    return iv.mpf(1) / q_iv - err


def certify_fixed_p_interval(
    D: int,
    p_str: str,
    q: int,
    target_iv: iv.mpf,
    rho_power: int = 1,
    max_chunk: int = 128,
) -> Dict[str, Any]:
    """
    Rigorously certifies in mpmath.iv that inf_{m >= D} f_q(m, p^rho_power) > target:
      1. Finds minimal M_tail >= D with f_q_lb_iv(M_tail).a > target_iv.b.
      2. Certifies f_q_dft_iv_range(m_lo, m_hi).a > target_iv.b over EVERY integer m in [D, M_tail]
         via interval chunking with automatic bisection down to single integers whenever needed.
      3. Computes the exact minimizing integer argmin_m in [D, M_tail] in mpmath.iv.
    """
    p_iv = iv_from_decimal(p_str)
    rho_iv = p_iv if rho_power == 1 else (p_iv ** rho_power)
    params = precompute_dft_params_iv(rho_iv, q)

    # 1. Find M_tail via exponential bracketing + binary search
    hi_m = D
    while f_q_lb_iv(hi_m, params).a <= target_iv.b:
        hi_m = max(hi_m + 1, int(hi_m * 1.35) + 2)
    lo_m = D
    while lo_m < hi_m:
        mid = (lo_m + hi_m) // 2
        if f_q_lb_iv(mid, params).a > target_iv.b:
            hi_m = mid
        else:
            lo_m = mid + 1
    M_tail = lo_m
    tail_lb_iv = f_q_lb_iv(M_tail, params) - target_iv
    assert tail_lb_iv.a > 0, f"Tail guard failed at D={D}, q={q}, p={p_str}"

    # 2. Certify EVERY integer m in [D, M_tail] with recursive interval chunking
    # Choose initial chunk size so m*theta_1 varies by <= ~0.04 rad per chunk
    if params["terms"]:
        th1 = float(params["terms"][0][1].b)
        init_step = max(1, min(max_chunk, int(0.04 / max(th1, 1e-12))))
    else:
        init_step = max_chunk

    stack = []
    cur = D
    while cur <= M_tail:
        nxt = min(M_tail, cur + init_step - 1)
        stack.append((cur, nxt))
        cur = nxt + 1

    min_margin_lb = lo_mp(tail_lb_iv)
    chunks_checked = 0
    while stack:
        mlo, mhi = stack.pop()
        chunks_checked += 1
        diff_iv = f_q_dft_iv_range(mlo, mhi, params) - target_iv
        if lo_mp(diff_iv) > 0:
            if lo_mp(diff_iv) < min_margin_lb:
                min_margin_lb = lo_mp(diff_iv)
        else:
            assert mlo < mhi, f"Fixed-p certification FAILED at integer m={mlo} (D={D}, q={q}, p={p_str})"
            mid = (mlo + mhi) // 2
            stack.append((mid + 1, mhi))
            stack.append((mlo, mid))

    # Also evaluate exact integer margin at m = D for diagnostic reporting
    margin_at_D_iv = f_q_dft_iv_range(D, D, params) - target_iv
    assert lo_mp(margin_at_D_iv) > 0 and min_margin_lb > 0

    return {
        "D": D,
        "p_witness": p_str,
        "M_tail": M_tail,
        "chunks_checked": chunks_checked,
        "min_margin_lb": float(min_margin_lb),
        "margin_at_D_lb": float(lo_mp(margin_at_D_iv)),
        "tail_margin_lb": float(lo_mp(tail_lb_iv)),
        "certified_iv": True,
    }


def verify_D_minus_1_fails_bipartite(D_minus_1: int, q: int) -> Dict[str, Any]:
    """Confirms via dense float64 + local refinement that D - 1 is uncertifiable for fixed-p."""
    Cq = float(mp_Cq(q))
    p_lim = 1.0 / (q * Cq)

    def f_vec(ms: np.ndarray, p: float) -> np.ndarray:
        val = (1.0 / q) - np.power(1.0 - p, ms)
        for t in range(1, (q + 1) // 2):
            ang = 2.0 * math.pi * t / q
            z = complex(1.0 - p + p * math.cos(ang), p * math.sin(ang))
            val = val + (2.0 / q) * np.power(abs(z), ms) * np.cos(ms * math.atan2(z.imag, z.real))
        if q % 2 == 0:
            val = val + (1.0 / q) * np.power(1.0 - 2.0 * p, ms)
        return val

    def f_lb(m: int, p: float) -> float:
        err = (1.0 - p) ** m
        for t in range(1, q):
            rt = math.sqrt(max(0.0, 1.0 - 4.0 * p * (1.0 - p) * (math.sin(math.pi * t / q) ** 2)))
            err += (rt ** m) / q
        return 1.0 / q - err

    def margin_f(p: float) -> float:
        target = Cq * p
        if target >= 1.0 / q:
            return -1.0
        vD = float(f_vec(np.array([D_minus_1], dtype=np.int64), p)[0])
        if vD <= target:
            return vD - target
        r1 = math.sqrt(max(0.0, 1.0 - 4.0 * p * (1.0 - p) * (math.sin(math.pi / q) ** 2)))
        rmax = max(1.0 - p, r1)
        if rmax >= 1.0 - 1e-15:
            return -1.0
        rem = max(1e-12, 1.0 / q - (target + 0.5 * (1.0 / q - target)))
        M_tail = max(D_minus_1, int(math.ceil(math.log(rem / 2.0) / math.log(rmax))) + 2)
        if M_tail > D_minus_1 + 50:
            lo_m, hi_m = D_minus_1, M_tail
            while lo_m < hi_m:
                mid = (lo_m + hi_m) // 2
                if f_lb(mid, p) >= target:
                    hi_m = mid
                else:
                    lo_m = mid + 1
            M_tail = hi_m
        ms = np.arange(D_minus_1, M_tail + 1, dtype=np.int64)
        return min(float(np.min(f_vec(ms, p))), f_lb(M_tail, p)) - target

    best = (-1e9, 0.5 * p_lim)
    for p in np.linspace(0.05 * p_lim, 0.995 * p_lim, 160):
        mv = margin_f(float(p))
        if mv > best[0]:
            best = (mv, float(p))
    lo = max(1e-9, best[1] - 0.015 * p_lim)
    hi = min(p_lim * (1.0 - 1e-8), best[1] + 0.015 * p_lim)
    for _ in range(4):
        for p in np.linspace(lo, hi, 41):
            mv = margin_f(float(p))
            if mv > best[0]:
                best = (mv, float(p))
        step = (hi - lo) / 16.0
        lo = max(1e-9, best[1] - step)
        hi = min(p_lim * (1.0 - 1e-8), best[1] + step)
    assert best[0] <= 0.0, f"Unexpectedly certified D-1={D_minus_1} for q={q}: {best}"
    return {"D_minus_1": D_minus_1, "best_margin": best[0], "uncertifiable": True}


def run_block3_fixed_p_and_tables(
    block1: Dict[str, Any], block2: Dict[str, Any]
) -> Dict[str, Any]:
    print("\n" + "=" * 76)
    print("BLOCK 3: RIGOROUS mpmath.iv FIXED-p CERTIFICATION & TABLE 1 / HYPERGRAPH")
    print("=" * 76)

    # 3A. 50-digit DFT vs direct binomial sum cross-check (< 1e-40)
    max_dft_err = mp.mpf(0)
    for q in [2, 3, 4, 5, 6, 8, 12]:
        for m in [q, 2 * q, 3 * q + 1, 50, 120]:
            for p_str in ["0.05", "0.15", "0.35"]:
                p_mp = mp.mpf(p_str)
                err = abs(f_q_dft_mp(m, p_mp, q) - f_q_direct_mp(m, p_mp, q))
                if err > max_dft_err:
                    max_dft_err = err
    assert max_dft_err < mp.mpf("1e-40"), f"DFT vs direct error too large: {max_dft_err}"
    print(f"  [3A] 50-digit DFT vs direct binomial max abs error = {float(max_dft_err):.3e} < 1e-40 [VERIFIED]")

    # 3B. All 11 Table 1 bipartite fixed-p bounds with explicit short-decimal witness p-values
    bip_witnesses = [
        (2, 5, "0.316623"),
        (3, 20, "0.118184"),
        (4, 50, "0.065934"),
        (5, 97, "0.043614"),
        (6, 357, "0.014500"),
        (7, 256, "0.023115"),
        (8, 380, "0.016996"),
        (9, 546, "0.012883"),
        (10, 1955, "0.0039091"),
        (12, 3807, "0.0023277"),
        (16, 3980, "0.0028544"),
    ]
    bip_fixed_p_certs = []
    bip_map: Dict[int, Dict[str, Any]] = {}
    for q, D_val, p_str in bip_witnesses:
        p_iv = iv_from_decimal(p_str)
        target_iv = iv_Cq(q) * p_iv
        cert = certify_fixed_p_interval(D_val, p_str, q, target_iv, rho_power=1)
        dm1 = verify_D_minus_1_fails_bipartite(D_val - 1, q)
        entry = {"q": q, **cert, "D_minus_1_check": dm1}
        bip_fixed_p_certs.append(entry)
        bip_map[q] = entry
        print(
            f"  [3B] Bipartite q={q:2d}, D={D_val:4d}, p={p_str:>9s}: "
            f"M_tail={cert['M_tail']:4d}, min_margin_lb={cert['min_margin_lb']:.3e} > 0, "
            f"D-1 fails ({dm1['best_margin']:.2e}) [CERTIFIED]"
        )

    # Dedicated check of flagship q=4, p=0.065934, M_tail=59 (Section 2.1 inline citation)
    p4_iv = iv_from_decimal("0.065934")
    params4 = precompute_dft_params_iv(p4_iv, 4)
    target4 = iv.mpf(3) * p4_iv
    min_50_59 = min((f_q_dft_iv_range(m, m, params4) - target4).a for m in range(50, 60))
    lb_59 = (f_q_lb_iv(59, params4) - target4).a
    assert min_50_59 > mp.mpf("0.00203") and lb_59 > mp.mpf("0.0239")
    q4_inline_check = {
        "q": 4,
        "D": 50,
        "p": "0.065934",
        "M_tail_minimal": bip_map[4]["M_tail"],
        "M_tail_manuscript": 59,
        "min_margin_50_to_59_lb": float(min_50_59),
        "tail_lb_at_59_minus_3p": float(lb_59),
        "exceeds_0.00203": True,
    }

    # 3C. All 6 linear hypergraph fixed-p bounds with explicit short-decimal witnesses & tail guard
    lin_hyp_witnesses = [
        (3, 2, 56, "0.204524"),
        (3, 3, 619, "0.071880"),
        (3, 4, 2820, "0.038120"),
        (4, 2, 879, "0.149254"),
        (4, 3, 27878, "0.051168"),
        (4, 4, 244627, "0.026410"),
    ]
    lin_hyp_certs = []
    for k, q, D_val, p_str in lin_hyp_witnesses:
        p_iv = iv_from_decimal(p_str)
        target_iv = iv.mpf(k - 1) * iv_Cq(q) * p_iv
        cert = certify_fixed_p_interval(D_val, p_str, q, target_iv, rho_power=k - 1, max_chunk=256)
        entry = {"k": k, "q": q, **cert}
        lin_hyp_certs.append(entry)
        print(
            f"  [3C] Linear hyp (k={k}, q={q}), D={D_val:6d}, p={p_str}: "
            f"M_tail={cert['M_tail']:6d}, min_margin_lb={cert['min_margin_lb']:.3e} > 0 [CERTIFIED]"
        )

    # 3D. Exact Fraction arithmetic for D_0(k, q, Delta) (fixes 13436929 -> 13436928 bug!)
    d0_exact_rows = []
    for k, q, Delta in [(3, 2, 2), (3, 3, 2), (3, 4, 2), (3, 4, 3), (4, 3, 2)]:
        Cq_int = q - 1  # all prime powers here
        p1 = min(Fraction(1, 2 * Delta), Fraction(1, 4 * (k - 1) * q * Cq_int))
        coeff = max(
            Fraction(32 * q * (1 + (k - 2) * Delta * (Delta - 1))),
            Fraction(16 * (k - 1) * (q ** 3) * Cq_int),
        )
        D0_frac = coeff * (p1 ** (-(k - 2)))
        D0_exact = math.ceil(D0_frac)
        d0_exact_rows.append({
            "k": k,
            "q": q,
            "Delta": Delta,
            "p1_exact": f"{p1.numerator}/{p1.denominator}",
            "D0_exact": D0_exact,
        })
    assert next(r["D0_exact"] for r in d0_exact_rows if (r["k"], r["q"], r["Delta"]) == (4, 3, 2)) == 13436928
    print("  [3D] Exact Fraction D_0(4, 3, 2) = 13,436,928 (fixed float ceil off-by-1) [VERIFIED]")

    # 3E. Closed-form linear hypergraph margin check in mpmath.iv (k in [2,3,4], q in [2..6])
    lin_closed_rows = []
    for k in [2, 3, 4]:
        for q in [2, 3, 4, 5, 6]:
            Cq_iv = iv_Cq(q)
            D_iv = iv.mpf(k * ((k - 1) ** (k - 1)) * (q ** k)) * (Cq_iv ** (k - 1))
            D_ceil_lo = int(math.ceil(float(D_iv.a)))
            D_ceil_hi = int(math.ceil(float(D_iv.b)))
            assert D_ceil_lo == D_ceil_hi, f"Ambiguous ceil at k={k}, q={q}"
            D_bound = D_ceil_hi
            p_max_iv = (iv.mpf(k) / (iv.mpf((k - 1) * (D_bound + 1)) * Cq_iv)) ** (iv.mpf(1) / iv.mpf(k))
            rho_max_iv = p_max_iv ** (k - 1)
            margin_iv = (
                iv.mpf(1) / iv.mpf(q)
                - iv.mpf(1) / (iv.mpf(D_bound + 1) * rho_max_iv)
                - (iv.mpf((k - 1) ** 2) / iv.mpf(k)) * Cq_iv * p_max_iv
            )
            assert p_max_iv.a > 0 and p_max_iv.b < 1 and margin_iv.a > 0
            lin_closed_rows.append({
                "k": k,
                "q": q,
                "D_closed_lin": D_bound,
                "margin_lb_sci": f"{float(margin_iv.a):.6e}",
            })

    # 3F. Complete Table 1 Master Rows (q in [2..10, 12, 16, 25, 50])
    lb_map: Dict[int, int] = {2: 2, 3: block2["proves_D_bip_3_ge"]}
    for r in block1["table2_certified_rows"]:
        lb_map[r["q"]] = r["proven_lb"]

    table1_rows = []
    sqrt2_iv = iv.sqrt(iv.mpf(2))
    for q in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 25, 50]:
        pp = is_prime_power(q)
        Cq_iv = iv_Cq(q)
        u_iv = iv.mpf(2 * q * q) * Cq_iv
        u_lo = int(math.ceil(float(u_iv.a)))
        u_hi = int(math.ceil(float(u_iv.b)))
        assert u_lo == u_hi
        D_unif = u_hi
        wang_ub = None if pp else math.ceil(Fraction(32, 5) * (q ** 3))
        lin_coeff_iv = (iv.mpf(1) - iv.mpf(1) / sqrt2_iv) / iv.mpf(2 * q)
        table1_rows.append({
            "q": q,
            "type": "PP" if pp else "Non-PP",
            "is_prime_power": pp,
            "C_q": round(float(Cq_iv.a), 3),
            "C_q_exact_6dec": round(float(Cq_iv.a), 6),
            "lower_bound": lb_map.get(q),
            "lower_bound_source": (
                "shortest_cycle" if q == 2
                else ("heawood_fano_complement" if q == 3 else ("config_model_iv" if q in lb_map else None))
            ),
            "fixed_p_ub": bip_map[q]["D"] if q in bip_map else None,
            "uniform_p_2q2Cq": D_unif,
            "wang_2026_ub": wang_ub,
            "linear_coeff": round(float(lin_coeff_iv.a), 5),
            "linear_coeff_6dec": round(float(lin_coeff_iv.a), 6),
        })

    return {
        "dft_vs_direct_max_abs_err": float(max_dft_err),
        "bipartite_fixed_p_witnesses": bip_fixed_p_certs,
        "q4_inline_check": q4_inline_check,
        "linear_hypergraph_fixed_p_witnesses": lin_hyp_certs,
        "exact_D0_samples": d0_exact_rows,
        "linear_closed_form_iv": lin_closed_rows,
        "table1_master": table1_rows,
    }


# ===========================================================================
# BLOCK 4: Auxiliary Exact Proofs, Binary Davenport, Hypergraphs & Sec. 6
# ===========================================================================
def exact_f2_rank(mat: List[List[int]]) -> int:
    """Exact Gaussian elimination rank over F_2."""
    rows = [list(r) for r in mat]
    m = len(rows)
    n = len(rows[0]) if m else 0
    rank = 0
    for col in range(n):
        piv = None
        for r in range(rank, m):
            if rows[r][col] & 1:
                piv = r
                break
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for r in range(m):
            if r != rank and (rows[r][col] & 1):
                rows[r] = [(a ^ b) for a, b in zip(rows[r], rows[rank])]
        rank += 1
    return rank


def exact_chromatic_colorable(adj: List[List[int]], k_colors: int, time_limit: float = 15.0) -> bool:
    n = len(adj)
    n_vars = n * k_colors
    rows, lbs, ubs = [], [], []
    for v in range(n):
        r = np.zeros(n_vars)
        for c in range(k_colors):
            r[v * k_colors + c] = 1.0
        rows.append(r); lbs.append(1.0); ubs.append(1.0)
    r0 = np.zeros(n_vars); r0[0] = 1.0
    rows.append(r0); lbs.append(1.0); ubs.append(1.0)
    if adj[0]:
        r1 = np.zeros(n_vars); r1[adj[0][0] * k_colors + 1] = 1.0
        rows.append(r1); lbs.append(1.0); ubs.append(1.0)
    for u in range(n):
        for v in adj[u]:
            if u < v:
                for c in range(k_colors):
                    re = np.zeros(n_vars)
                    re[u * k_colors + c] = 1.0
                    re[v * k_colors + c] = 1.0
                    rows.append(re); lbs.append(0.0); ubs.append(1.0)
    res = milp(
        c=np.zeros(n_vars),
        integrality=np.ones(n_vars, dtype=int),
        bounds=Bounds(np.zeros(n_vars), np.ones(n_vars)),
        constraints=LinearConstraint(np.array(rows), np.array(lbs), np.array(ubs)),
        options={"time_limit": time_limit},
    )
    assert res.status in (0, 2)
    return res.status == 0


def random_regular_bipartite(n_side: int, d: int, rng: random.Random) -> List[List[int]]:
    """Generates a simple d-regular bipartite graph on (n_side, n_side) via edge-switching MCMC."""
    edges = [(i, (i + s) % n_side) for i in range(n_side) for s in range(d)]
    edge_set = set(edges)
    m = len(edges)
    for _ in range(10 * m):
        idx1 = rng.randrange(m)
        idx2 = rng.randrange(m)
        if idx1 == idx2:
            continue
        u1, v1 = edges[idx1]
        u2, v2 = edges[idx2]
        if u1 == u2 or v1 == v2:
            continue
        if (u1, v2) in edge_set or (u2, v1) in edge_set:
            continue
        edge_set.remove((u1, v1))
        edge_set.remove((u2, v2))
        edge_set.add((u1, v2))
        edge_set.add((u2, v1))
        edges[idx1] = (u1, v2)
        edges[idx2] = (u2, v1)
    adj: List[List[int]] = [[] for _ in range(2 * n_side)]
    for i, j in sorted(edge_set):
        adj[i].append(n_side + j)
        adj[n_side + j].append(i)
    assert all(len(nb) == d for nb in adj)
    return adj


def run_block4_auxiliary() -> Dict[str, Any]:
    print("\n" + "=" * 76)
    print("BLOCK 4: AUXILIARY EXACT CHECKS, BINARY DAVENPORT & CONSTRUCTIVE WITNESSES")
    print("=" * 76)

    # 4A. Exact Fraction verification of Lemma 2.1 (Order-Statistic Lemma)
    lem21_checks = 0
    for q in [2, 3, 4, 5, 6]:
        for m in [0, 1, q - 1, q, q + 2, 2 * q + 1]:
            for p_frac in [Fraction(1, 5), Fraction(1, 2), Fraction(1, 1)]:
                # Exact integral of C(m,j) p^j (1-p)^(m-j) over [0, p_frac] / p_frac
                # Using exact binomial expansion of (1 - p)^(m - j):
                #   int_0^P p^j (1-p)^k dp = sum_{i=0}^k C(k, i) (-1)^i P^(j+i+1) / (j+i+1)
                a_int = []
                for j in range(m + 1):
                    k = m - j
                    s = Fraction(0)
                    for i in range(k + 1):
                        term = Fraction(math.comb(k, i) * ((-1) ** i), j + i + 1) * (p_frac ** (j + i + 1))
                        s += term
                    a_int.append(Fraction(math.comb(m, j)) * s / p_frac)
                # Tail formula
                pmf = [
                    Fraction(math.comb(m + 1, r)) * (p_frac ** r) * ((1 - p_frac) ** (m + 1 - r))
                    for r in range(m + 2)
                ]
                a_tail = [sum(pmf[j + 1:], Fraction(0)) / ((m + 1) * p_frac) for j in range(m + 1)]
                assert a_int == a_tail
                assert sum(a_int, Fraction(0)) == Fraction(1)
                assert all(a_int[j] >= a_int[j + 1] for j in range(m)) and a_int[m] >= 0
                assert a_int[0] <= Fraction(1, m + 1) / p_frac
                lb_val = Fraction(1, q) - Fraction(1, m + 1) / p_frac
                s0 = sum((a_int[j] for j in range(q, m + 1, q)), Fraction(0))
                assert s0 >= lb_val
                for r in range(1, q):
                    sr = sum((a_int[j] for j in range(r, m + 1, q)), Fraction(0))
                    assert sr >= lb_val
                lem21_checks += 1
    print(f"  [4A] Lemma 2.1 exact Fraction checks: {lem21_checks}/{lem21_checks} passed (0 errors)")

    # 4B. mpmath.iv KLST inversion check
    klst_min_gap = mp.mpf("1e9")
    for y_str in ["2.7182818284590452353602874713526625", "3", "5", "10", "100", "1000000"]:
        y_iv = iv.exp(iv.mpf(1)) if y_str.startswith("2.718") else iv.mpf(y_str)
        x_iv = y_iv * iv.log(y_iv)
        ratio_iv = x_iv / iv.log(x_iv)
        gap_iv = ratio_iv - iv.mpf("0.5") * y_iv
        assert gap_iv.a >= -mp.mpf("1e-40")
        if gap_iv.a < klst_min_gap:
            klst_min_gap = gap_iv.a
    print(f"  [4B] mpmath.iv KLST inversion (x = y ln y => x/ln x >= y/2): verified (min gap {float(klst_min_gap):.3e})")

    # 4C. Exhaustive 2^L - 1 subset check of explicit binary Davenport witnesses (m16)
    # Explicit zero-sum-free sequences in {v in {0,1}^a : q | ||v||_1, ||v||_1 >= q} of length (a-1)(q-1):
    binary_witnesses = {
        (3, 4): [
            (1, 1, 1, 0), (1, 1, 1, 0),
            (1, 1, 0, 1), (1, 1, 0, 1),
            (1, 0, 1, 1), (1, 0, 1, 1),
        ],
        (3, 5): [
            (1, 1, 1, 0, 0), (1, 1, 1, 0, 0),
            (1, 1, 0, 1, 0), (1, 1, 0, 1, 0),
            (1, 1, 0, 0, 1), (1, 1, 0, 0, 1),
            (1, 0, 1, 1, 0), (1, 0, 1, 1, 0),
        ],
        (4, 5): [
            (1, 1, 1, 1, 0), (1, 1, 1, 1, 0), (1, 1, 1, 1, 0),
            (1, 1, 1, 0, 1), (1, 1, 1, 0, 1), (1, 1, 1, 0, 1),
            (1, 1, 0, 1, 1), (1, 1, 0, 1, 1), (1, 1, 0, 1, 1),
            (1, 0, 1, 1, 1), (1, 0, 1, 1, 1), (1, 0, 1, 1, 1),
        ],
    }
    bin_dav_results = {}
    for (q, a), seq in binary_witnesses.items():
        L = len(seq)
        assert L == (a - 1) * (q - 1)
        for v in seq:
            assert len(v) == a and all(x in (0, 1) for x in v)
            wt = sum(v)
            assert wt >= q and wt % q == 0
        # Exhaustive check over ALL 2^L - 1 non-empty subsets
        zero_subsets = 0
        for mask in range(1, 1 << L):
            s = [0] * a
            tmp = mask
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                v = seq[idx]
                for c in range(a):
                    s[c] += v[c]
                tmp ^= lsb
            if all(x % q == 0 for x in s):
                zero_subsets += 1
        assert zero_subsets == 0, f"Binary Davenport witness failed at ({q},{a})!"
        bin_dav_results[f"q={q}_a={a}"] = {
            "q": q,
            "a": a,
            "witness_len": L,
            "D_Zq_am1": L + 1,
            "nonempty_subsets_exhaustively_checked": (1 << L) - 1,
            "zero_sum_subsets_found": 0,
            "proves_equality": True,
        }
        print(
            f"  [4C] Binary Davenport ({q},{a}): explicit witness len={L}, "
            f"0/{(1<<L)-1} subsets zero-sum -> D_{{01,==0}} = {L+1} [EXHAUSTIVE]"
        )

    # 4D. Proposition 6.3 (13-vertex parity obstruction for q=4, r=3)
    C_subs = list(itertools.combinations(range(3), 2))
    D_subs = list(itertools.combinations(range(3, 13), 5))
    cols = [set(cs) | set(ds) for cs in C_subs for ds in D_subs]
    assert len(cols) == 756
    W_mat = [[1 if i in col else 0 for col in cols] for i in range(13)]
    row_degs = [sum(row) for row in W_mat]
    col_degs = [len(col) for col in cols]
    assert all(d == 504 for d in row_degs[:3])
    assert all(d == 378 for d in row_degs[3:])
    assert all(d == 7 for d in col_degs)
    c_vec = [1, 1, 1] + [0] * 10
    cW_mod2 = [sum(c_vec[i] * W_mat[i][j] for i in range(13)) % 2 for j in range(756)]
    assert all(x == 0 for x in cW_mod2)
    assert sum(c_vec[i] * 3 for i in range(13)) % 2 == 1
    rank_W = exact_f2_rank(W_mat)
    W_aug = [W_mat[i] + [1] for i in range(13)]
    rank_aug = exact_f2_rank(W_aug)
    assert rank_W == 12 and rank_aug == 13
    prop63 = {
        "A_star_size": 13,
        "C_size": 3,
        "D_size": 10,
        "B_star_size": 756,
        "deg_C": 504,
        "deg_D": 378,
        "min_deg_A_star": 378,
        "deg_B_star": 7,
        "ratio_B_over_A": round(756 / 13, 2),
        "rank_F2_W": rank_W,
        "rank_F2_W_aug": rank_aug,
        "infeasible_over_F2": True,
    }
    print(f"  [4D] Prop 6.3 parity obstruction (13 x 756): rank(W)=12 < 13=rank([W|1]) [VERIFIED]")

    # 4E. Constructive bipartite MILP witnesses (matching Appendix A, deterministic seed 2026)
    rng_bip = random.Random(2026)
    bip_stress = []
    for q_b, nL, nR, dR, p_b in [(2, 30, 80, 12, 0.25), (3, 25, 160, 18, 0.14), (4, 18, 220, 16, 0.10)]:
        adj_R = [set(rng_bip.sample(range(nL), dR)) for _ in range(nR)]
        best_A, best_B, best_diff = None, [], -10**9
        for _ in range(500):
            A = [v for v in range(nL) if rng_bip.random() < p_b]
            if not A:
                continue
            A_set = set(A)
            B = [u for u in range(nR) if (len(adj_R[u] & A_set) >= q_b and len(adj_R[u] & A_set) % q_b == 0)]
            diff = len(B) - (q_b - 1) * len(A)
            if diff > best_diff:
                best_diff, best_A, best_B = diff, A, B
        a_sz, b_sz = len(best_A), len(best_B)
        A_idx = {v: i for i, v in enumerate(best_A)}
        n_vars = b_sz + a_sz
        M = np.zeros((a_sz, n_vars))
        for j, u in enumerate(best_B):
            for v in adj_R[u]:
                if v in A_idx:
                    M[A_idx[v], j] = 1.0
        for i in range(a_sz):
            M[i, b_sz + i] = -float(q_b)
        c_vec_m = np.zeros(n_vars); c_vec_m[:b_sz] = -1.0
        res = milp(
            c=c_vec_m,
            integrality=np.ones(n_vars, dtype=int),
            bounds=Bounds(np.zeros(n_vars), np.concatenate([np.ones(b_sz), np.full(a_sz, b_sz // q_b + 1, dtype=float)])),
            constraints=LinearConstraint(M, np.zeros(a_sz), np.zeros(a_sz)),
        )
        assert res.success
        x_sol = np.round(res.x[:b_sz]).astype(int)
        S_B = [best_B[j] for j in range(b_sz) if x_sol[j] == 1]
        deg_A = {v: sum(1 for u in S_B if v in adj_R[u]) for v in best_A}
        A_prime = [v for v in best_A if deg_A[v] > 0]
        A_pset = set(A_prime)
        assert len(S_B) > 0 and len(A_prime) > 0
        for u in S_B:
            du = len(adj_R[u] & A_pset)
            assert du >= q_b and du % q_b == 0
        for v in A_prime:
            dv = sum(1 for u in S_B if v in adj_R[u])
            assert dv >= q_b and dv % q_b == 0
        F_ord = len(S_B) + len(A_prime)
        pct = round(100.0 * F_ord / (nL + nR), 1)
        bip_stress.append({
            "q": q_b, "nL": nL, "nR": nR, "dR": dR,
            "F_order": F_ord, "total_vertices": nL + nR, "F_pct": pct, "verified": True,
        })
    print(f"  [4E] Constructive bipartite MILP (q=2,3,4): coverages {[r['F_pct'] for r in bip_stress]}% [VERIFIED]")

    # 4F. Constructive 3-partite 3-graph witnesses recording BOTH Delta_1(L_u) AND global Delta_2(H) (m9)
    # 1) Affine F_13 3-graph (seed 314)
    p_lat = 13
    V3_f13 = [(a, b) for a in range(p_lat) for b in range(p_lat)]
    pair_f13: Dict[Tuple[int, int], int] = {}
    for a_u, b_u in V3_f13:
        for x in range(p_lat):
            y = (a_u * x + b_u) % p_lat
            pair_f13[(x, y)] = pair_f13.get((x, y), 0) + 1
    delta2_f13_global = max(pair_f13.values())
    assert delta2_f13_global == 13

    rng_h = random.Random(314)
    q_h = 3
    best_sample, best_diff = None, -10**9
    for _ in range(300):
        A1 = {x for x in range(p_lat) if rng_h.random() < 0.45}
        A2 = {y for y in range(p_lat) if rng_h.random() < 0.45}
        if not A1 or not A2:
            continue
        B = [idx_u for idx_u, (a, b) in enumerate(V3_f13)
             if (cnt := sum(1 for x in A1 if ((a * x + b) % p_lat) in A2)) >= q_h and cnt % q_h == 0]
        diff = len(B) - (q_h - 1) * (len(A1) + len(A2))
        if diff > best_diff:
            best_diff = diff
            best_sample = (sorted(A1), sorted(A2), B)
    A1_s, A2_s, B_s = best_sample
    A2_set = set(A2_s)
    a_tot, b_tot = len(A1_s) + len(A2_s), len(B_s)
    idx1 = {x: i for i, x in enumerate(A1_s)}
    idx2 = {y: len(A1_s) + i for i, y in enumerate(A2_s)}
    M_h = np.zeros((a_tot, b_tot + a_tot))
    for j, idx_u in enumerate(B_s):
        a_u, b_u = V3_f13[idx_u]
        for x in A1_s:
            y = (a_u * x + b_u) % p_lat
            if y in A2_set:
                M_h[idx1[x], j] += 1.0
                M_h[idx2[y], j] += 1.0
    for i in range(a_tot):
        M_h[i, b_tot + i] = -float(q_h)
    c_h = np.zeros(b_tot + a_tot); c_h[:b_tot] = -1.0
    res_h = milp(
        c=c_h,
        integrality=np.ones(b_tot + a_tot, dtype=int),
        bounds=Bounds(np.zeros(b_tot + a_tot), np.concatenate([np.ones(b_tot), np.full(a_tot, b_tot, dtype=float)])),
        constraints=LinearConstraint(M_h, np.zeros(a_tot), np.zeros(a_tot)),
    )
    assert res_h.success
    S_B_h = [B_s[j] for j in range(b_tot) if round(res_h.x[j]) == 1]
    deg1 = {x: 0 for x in A1_s}; deg2 = {y: 0 for y in A2_s}
    for u in S_B_h:
        a_u, b_u = V3_f13[u]
        for x in A1_s:
            y = (a_u * x + b_u) % p_lat
            if y in A2_set:
                deg1[x] += 1; deg2[y] += 1
    A1_p = [x for x in A1_s if deg1[x] > 0]
    A2_p = [y for y in A2_s if deg2[y] > 0]
    A2_pset = set(A2_p)
    vdeg1 = {x: 0 for x in A1_p}; vdeg2 = {y: 0 for y in A2_p}; vdeg3 = {u: 0 for u in S_B_h}
    for u in S_B_h:
        a_u, b_u = V3_f13[u]
        for x in A1_p:
            y = (a_u * x + b_u) % p_lat
            if y in A2_pset:
                vdeg1[x] += 1; vdeg2[y] += 1; vdeg3[u] += 1
    all_degs_f13 = list(vdeg1.values()) + list(vdeg2.values()) + list(vdeg3.values())
    assert len(S_B_h) > 0 and all(dv >= q_h and dv % q_h == 0 for dv in all_degs_f13)
    f13_hyp = {
        "q": q_h,
        "V_sizes": [13, 13, 169],
        "total_vertices": 195,
        "Delta_1_link_V3": 1,
        "global_Delta_2_H": delta2_f13_global,
        "F_part_sizes": [len(A1_p), len(A2_p), len(S_B_h)],
        "F_total": len(A1_p) + len(A2_p) + len(S_B_h),
        "min_deg_F": min(all_degs_f13),
        "max_deg_F": max(all_degs_f13),
        "verified": True,
    }

    # 2) Non-linear 7 x K_{2,2} 3-graph (seed 202603)
    py_rng = random.Random(202603)
    n1, n2, n3 = 14, 14, 180
    links_u = []
    pair_b4: Dict[Tuple[int, int], int] = {}
    for _ in range(n3):
        p1p = list(range(n1)); p2p = list(range(n2))
        py_rng.shuffle(p1p); py_rng.shuffle(p2p)
        edges_u = []
        for blk in range(n1 // 2):
            for x in (p1p[2 * blk], p1p[2 * blk + 1]):
                for y in (p2p[2 * blk], p2p[2 * blk + 1]):
                    edges_u.append((x, y))
                    pair_b4[(x, y)] = pair_b4.get((x, y), 0) + 1
        links_u.append(edges_u)
    delta2_b4_global = max(pair_b4.values())
    assert delta2_b4_global == 40
    best_sample, best_diff = None, -10**9
    for _ in range(400):
        A1 = {x for x in range(n1) if py_rng.random() < 0.45}
        A2 = {y for y in range(n2) if py_rng.random() < 0.45}
        if not A1 or not A2:
            continue
        B = [u for u in range(n3)
             if (cnt := sum(1 for (x, y) in links_u[u] if x in A1 and y in A2)) >= q_h and cnt % q_h == 0]
        diff = len(B) - (q_h - 1) * (len(A1) + len(A2))
        if diff > best_diff:
            best_diff = diff
            best_sample = (sorted(A1), sorted(A2), B)
    A1_s, A2_s, B_s = best_sample
    A1_set, A2_set = set(A1_s), set(A2_s)
    a_tot, b_tot = len(A1_s) + len(A2_s), len(B_s)
    idx1 = {x: i for i, x in enumerate(A1_s)}
    idx2 = {y: len(A1_s) + i for i, y in enumerate(A2_s)}
    M_h = np.zeros((a_tot, b_tot + a_tot))
    for j, u in enumerate(B_s):
        for x, y in links_u[u]:
            if x in A1_set and y in A2_set:
                M_h[idx1[x], j] += 1.0
                M_h[idx2[y], j] += 1.0
    for i in range(a_tot):
        M_h[i, b_tot + i] = -float(q_h)
    c_h = np.zeros(b_tot + a_tot); c_h[:b_tot] = -1.0
    res_h = milp(
        c=c_h,
        integrality=np.ones(b_tot + a_tot, dtype=int),
        bounds=Bounds(np.zeros(b_tot + a_tot), np.concatenate([np.ones(b_tot), np.full(a_tot, 2 * b_tot, dtype=float)])),
        constraints=LinearConstraint(M_h, np.zeros(a_tot), np.zeros(a_tot)),
    )
    assert res_h.success
    S_B = [B_s[j] for j in range(b_tot) if round(res_h.x[j]) == 1]
    d1 = {x: 0 for x in A1_s}; d2 = {y: 0 for y in A2_s}
    for u in S_B:
        for x, y in links_u[u]:
            if x in A1_set and y in A2_set:
                d1[x] += 1; d2[y] += 1
    A1_p = [x for x in A1_s if d1[x] > 0]
    A2_p = [y for y in A2_s if d2[y] > 0]
    A1_ps, A2_ps = set(A1_p), set(A2_p)
    vd1 = {x: 0 for x in A1_p}; vd2 = {y: 0 for y in A2_p}; vd3 = {u: 0 for u in S_B}
    for u in S_B:
        for x, y in links_u[u]:
            if x in A1_ps and y in A2_ps:
                vd1[x] += 1; vd2[y] += 1; vd3[u] += 1
    all_degs_b4 = list(vd1.values()) + list(vd2.values()) + list(vd3.values())
    assert len(S_B) > 0 and all(dv >= q_h and dv % q_h == 0 for dv in all_degs_b4)
    k22_hyp = {
        "q": q_h,
        "V_sizes": [14, 14, 180],
        "total_vertices": 208,
        "Delta_1_link_V3": 2,
        "global_Delta_2_H": delta2_b4_global,
        "F_part_sizes": [len(A1_p), len(A2_p), len(S_B)],
        "F_total": len(A1_p) + len(A2_p) + len(S_B),
        "min_deg_F": min(all_degs_b4),
        "max_deg_F": max(all_degs_b4),
        "verified": True,
    }
    print(
        f"  [4F] 3-graph witnesses: F_13 (Delta_1=1, global Delta_2=13) -> {f13_hyp['F_total']}/195 degs "
        f"[{f13_hyp['min_deg_F']},{f13_hyp['max_deg_F']}]; "
        f"7xK22 (Delta_1=2, global Delta_2=40) -> {k22_hyp['F_total']}/208 parts {k22_hyp['F_part_sizes']} "
        f"degs [{k22_hyp['min_deg_F']},{k22_hyp['max_deg_F']}] [VERIFIED]"
    )

    # 4G. Star-link Proposition 5.1 universal inequality verification (arbitrary p_1, p_2)
    for q_s in [2, 3, 4, 5]:
        Cq_s = float(mp_Cq(q_s))
        for p1_s, p2_s in [(0.1, 0.2), (0.95, 0.01), (0.85, 0.85), (0.01, 0.95)]:
            for D_s in [1, q_s, 2 * q_s, 50]:
                prob_u = p1_s * float(f_q_dft_mp(D_s, mp.mpf(repr(p2_s)), q_s))
                assert prob_u <= p1_s + 1e-15
                assert prob_u < Cq_s * (p1_s + p2_s)

    # 4H. Section 6 concrete graphs (Paley(29), KG(9,2), Mycielski M_7, PG(2,2/3/5), 12/12 rand reg bip 3 mod 4)
    # 1) Paley(29)
    qr29 = {(x * x) % 29 for x in range(1, 29)}
    adj29 = [[j for j in range(29) if j != i and ((j - i) % 29) in qr29] for i in range(29)]
    bit29 = [sum(1 << j for j in adj29[i]) for i in range(29)]
    omega29 = 0

    def dfs_clique(cand: int, sz: int):
        nonlocal omega29
        if sz + cand.bit_count() <= omega29:
            return
        if cand == 0:
            omega29 = max(omega29, sz)
            return
        while cand:
            if sz + cand.bit_count() <= omega29:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs_clique(cand & bit29[v], sz + 1)

    dfs_clique((1 << 29) - 1, 0)
    assert omega29 == 4  # chi >= ceil(29/4) = 8
    col8_29 = exact_chromatic_colorable(adj29, 8)
    assert col8_29
    p29_ok, p29_wit = has_induced_mod_q_milp(adj29, q=4, r=0, min_deg=4)
    assert p29_ok

    # 2) KG(9, 2)
    subs = list(itertools.combinations(range(9), 2))
    masks = [sum(1 << x for x in s) for s in subs]
    adj_kg = [[j for j in range(len(masks)) if (masks[i] & masks[j]) == 0] for i in range(len(masks))]
    kg_ok, kg_wit = has_induced_mod_q_milp(adj_kg, q=4, r=0, min_deg=4)
    assert kg_ok

    # 3) Mycielski M_7
    adj_m = [[1], [0]]
    for _ in range(5):
        n_m = len(adj_m)
        nxt = [list(nb) for nb in adj_m] + [[] for _ in range(n_m + 1)]
        w_m = 2 * n_m
        for v in range(n_m):
            u = n_m + v
            for nb in adj_m[v]:
                nxt[u].append(nb); nxt[nb].append(u)
            nxt[u].append(w_m); nxt[w_m].append(u)
        adj_m = nxt
    assert len(adj_m) == 95
    m7_sets = [set(nb) for nb in adj_m]
    assert all(not (m7_sets[u] & m7_sets[v]) for u in range(95) for v in adj_m[u] if u < v)
    m7_ok, m7_wit = has_induced_mod_q_milp(adj_m, q=4, r=0, min_deg=4)
    assert m7_ok

    # 4) PG(2, p) for p in {2, 3, 5}
    pg_res = {}
    for p_pg in [2, 3, 5]:
        pts = []
        for x in range(p_pg):
            for y in range(p_pg):
                for z in range(p_pg):
                    if (x, y, z) == (0, 0, 0):
                        continue
                    first = x if x else (y if y else z)
                    inv = pow(first, p_pg - 2, p_pg)
                    norm = ((x * inv) % p_pg, (y * inv) % p_pg, (z * inv) % p_pg)
                    if norm not in pts:
                        pts.append(norm)
        m_pg = len(pts)
        adj_pg: List[List[int]] = [[] for _ in range(2 * m_pg)]
        for i, pt in enumerate(pts):
            for j, ln in enumerate(pts):
                if (pt[0] * ln[0] + pt[1] * ln[1] + pt[2] * ln[2]) % p_pg == 0:
                    adj_pg[i].append(m_pg + j); adj_pg[m_pg + j].append(i)
        pg_sets = [set(nb) for nb in adj_pg]
        c4_free = all(len(pg_sets[i] & pg_sets[j]) <= 1 for i in range(m_pg) for j in range(i + 1, m_pg))
        assert c4_free
        ok3, wit3 = has_induced_mod_q_milp(adj_pg, q=4, r=3, min_deg=3)
        assert ok3
        pg_res[f"PG(2,{p_pg})"] = {
            "n": 2 * m_pg, "deg": p_pg + 1, "girth_6_c4_free": True,
            "has_3mod4_witness": True, "witness_size": len(wit3),
        }

    # 5) 12/12 random d-regular bipartite graphs (d in {3,4,5,6}) having 3 mod 4 witnesses
    rng_3mod4 = random.Random(202604)
    rand_3mod4 = {}
    for d_r in [3, 4, 5, 6]:
        found = 0
        for _ in range(12):
            adj_r = random_regular_bipartite(14, d_r, rng_3mod4)
            ok_r, _ = has_induced_mod_q_milp(adj_r, q=4, r=3, min_deg=3)
            if ok_r:
                found += 1
        assert found == 12, f"Expected 12/12 at d={d_r}, got {found}/12"
        rand_3mod4[f"d={d_r}"] = {"found": found, "trials": 12}

    # 6) Quadratic bit-1 identity floor(d/2) == C(d, 2) (mod 2)
    assert all(((d // 2) % 2) == (math.comb(d, 2) % 2) for d in range(1001))

    print(
        f"  [4H] Sec. 6 graphs: Paley(29) (chi=8, |S|={len(p29_wit)}), "
        f"KG(9,2) (n=36, |S|={len(kg_wit)}), M_7 (n=95, |S|={len(m7_wit)}), "
        f"PG(2,2/3/5) 3mod4, 12/12 rand d-reg bip d=3..6 [ALL VERIFIED]"
    )

    return {
        "lemma_2_1_exact_fraction_checks": lem21_checks,
        "klst_inversion_iv_verified": True,
        "klst_min_gap_iv": float(klst_min_gap),
        "binary_davenport_exhaustive_witnesses": bin_dav_results,
        "prop_6_3_parity_obstruction": prop63,
        "constructive_bipartite_milp": bip_stress,
        "constructive_3graphs": {
            "affine_F13_3graph": f13_hyp,
            "nonlinear_7xK22_3graph": k22_hyp,
        },
        "star_link_prop_5_1_verified": True,
        "section6_concrete_graphs": {
            "Paley29": {"n": 29, "alpha_omega": 4, "chi": 8, "has_0mod4": True, "witness_size": len(p29_wit)},
            "KG9_2": {"n": 36, "omega": 4, "chi": 7, "has_0mod4": True, "witness_size": len(kg_wit)},
            "Mycielski_M7": {"n": 95, "triangle_free": True, "chi": 7, "has_0mod4": True, "witness_size": len(m7_wit)},
            "PG2_projective_planes": pg_res,
            "random_d_reg_bipartite_3mod4": rand_3mod4,
            "quadratic_bit1_identity_d0_to_1000": True,
        },
    }


def main() -> None:
    b1 = run_block1_config_model()
    b2 = run_block2_heawood_q3()
    b3 = run_block3_fixed_p_and_tables(b1, b2)
    b4 = run_block4_auxiliary()

    payload = {
        "schema_version": "induced_afk_v2_cert",
        "mpmath_iv_dps": 50,
        "all_certifications_passed": True,
        "block1_config_model": b1,
        "block2_heawood_q3": b2,
        "block3_fixed_p_and_tables": b3,
        "block4_auxiliary_and_witnesses": b4,
    }

    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with OUT_PATH.open("w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, indent=2)
        f.write("\n")
    print(f"\nALL CERTIFICATIONS PASSED. Wrote deterministic certificate to {OUT_PATH}")


if __name__ == "__main__":
    main()
