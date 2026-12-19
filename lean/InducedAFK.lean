import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# End-to-End Formalization of Theorem 1 (Bipartite Linear Induced AFK Theorem)

This file formalizes the complete, end-to-end proof of Theorem 1 with 0 `sorry` and 0 `axiom`:
for every integer `q ≥ 2`, real Davenport-constant slope `C ≥ 1`, and finite simple bipartite
graph `H` on disjoint independent vertex sets `L, R` (`L.card ≤ R.card`, `R.Nonempty`) where
every `u ∈ R` has at least `δ` neighbors in `L`:

1. **Part 1 (Order-Statistic Monotonicity & Modular Lower Bound):**
   `betaBinomWeight_eq_tail_sum`, `betaBinomWeight_antitone`, `betaBinomWeight_sum_eq_one`,
   `betaBinomWeight_zero_le`, `betaBinomWeight_mod_zero_ge`, and `betaBinomWeight_mod_res_ge`.
2. **Part 2 (Greedy Davenport Peeling Lemma):**
   `davenport_peeling`, parameterized by an explicit Davenport-constant hypothesis `hDav` for
   arbitrary real slope `C ≥ 0` (covering Olson 1969, van Emde Boas–Kruyswijk 1969 / Meshulam
   1990, and Wang 2026 simultaneously).
3. **Part 3 (Probabilistic Averaging, Isolated-Vertex Pruning & Complete Theorem 1):**
   `bipartite_induced_afk_margin`, `bipartite_induced_afk_exists` (at `δ ≥ 2 q² C`), and
   `bipartite_induced_afk_linear` (explicit linear size
   `((1 - 1 / Real.sqrt 2) / (2 * q)) * (L.card + R.card) + q ≤ F.card` at `δ ≥ 4 q² C`),
   together with `inducedDeg_eq_induce_degree` bridging `inducedDeg` to Mathlib's
   `(H.induce (F : Set V)).degree`.
-/

open scoped BigOperators
open Finset MeasureTheory

namespace InducedAFK

/-! ### Part 1: Uniform-`p` Order-Statistic Weights, Monotonicity, and Modular Lower Bound -/

/-- The Bernstein / binomial basis polynomial `C(m, j) * p^j * (1 - p)^(m - j)`. -/
noncomputable def bernsteinTerm (m j : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)

/-- The uniform-`p` averaged binomial weight on `[0, pmax]`. -/
noncomputable def betaBinomWeight (m j : ℕ) (pmax : ℝ) : ℝ :=
  (∫ p in (0 : ℝ)..pmax, bernsteinTerm m j p) / pmax

/-- Elementary binomial absorption: `(m + 1) * C(m, r) = C(m + 1, r + 1) * (r + 1)`. -/
lemma choose_absorb_left (m r : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) =
      (Nat.choose (m + 1) (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
  have h := Nat.add_one_mul_choose_eq m r
  exact_mod_cast h

/-- Elementary binomial absorption: `(m + 1) * C(m, r) = C(m + 1, r) * (m + 1 - r)` for `r ≤ m`. -/
lemma choose_absorb_right {m r : ℕ} (hr : r ≤ m) :
    ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) =
      (Nat.choose (m + 1) r : ℝ) * ((m + 1 - r : ℕ) : ℝ) := by
  have h1 : (m + 1) * Nat.choose m (m - r) = Nat.choose (m + 1) (m - r + 1) * (m - r + 1) :=
    Nat.add_one_mul_choose_eq m (m - r)
  have h2 : Nat.choose m (m - r) = Nat.choose m r := Nat.choose_symm hr
  have h3 : m - r + 1 = m + 1 - r := by omega
  have h4 : Nat.choose (m + 1) (m + 1 - r) = Nat.choose (m + 1) r :=
    Nat.choose_symm (by omega)
  rw [h2, h3, h4] at h1
  exact_mod_cast h1

/-- Telescoping sum over `Icc (j + 1) u`. -/
lemma sum_Icc_sub (f : ℕ → ℝ) {j u : ℕ} (h : j ≤ u) :
    ∑ r ∈ Finset.Icc (j + 1) u, (f (r - 1) - f r) = f j - f u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero =>
    have hempty : Finset.Icc (j + 1) (j + 0) = ∅ := by
      ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    simp only [add_zero, sub_self]
  | succ d ih =>
    have hins : Finset.Icc (j + 1) (j + (d + 1)) =
        insert (j + d + 1) (Finset.Icc (j + 1) (j + d)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : j + d + 1 ∉ Finset.Icc (j + 1) (j + d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnm, ih]
    have harg : j + d + 1 - 1 = j + d := by omega
    rw [harg]
    have hadd : j + (d + 1) = j + d + 1 := by omega
    rw [hadd]
    ring

/-- Derivative of a single term `C(m+1, r) * p^r * (1-p)^(m+1-r)` for `1 ≤ r ≤ m`. -/
lemma hasDerivAt_bernstein_interior {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (p : ℝ) :
    HasDerivAt (fun x => bernsteinTerm (m + 1) r x)
      (((m + 1 : ℕ) : ℝ) * (bernsteinTerm m (r - 1) p - bernsteinTerm m r p)) p := by
  unfold bernsteinTerm
  have hpow1 : HasDerivAt (fun x : ℝ => x ^ r) ((r : ℝ) * p ^ (r - 1)) p :=
    hasDerivAt_pow r p
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    have h := (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    simpa using h
  have hpow2 :
      HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1 - r))
        (((m + 1 - r : ℕ) : ℝ) * (1 - p) ^ (m + 1 - r - 1) * (-1)) p :=
    (hasDerivAt_pow (m + 1 - r) (1 - p)).comp p hsub
  have hcmul := HasDerivAt.const_mul (Nat.choose (m + 1) r : ℝ) hpow1
  have hmul : HasDerivAt (fun x : ℝ => (Nat.choose (m + 1) r : ℝ) * x ^ r * (1 - x) ^ (m + 1 - r))
      ((Nat.choose (m + 1) r : ℝ) * ((r : ℝ) * p ^ (r - 1)) * (1 - p) ^ (m + 1 - r) +
        (Nat.choose (m + 1) r : ℝ) * p ^ r *
          (((m + 1 - r : ℕ) : ℝ) * (1 - p) ^ (m + 1 - r - 1) * (-1))) p :=
    HasDerivAt.mul hcmul hpow2
  have heq :
      ((m + 1 : ℕ) : ℝ) * (bernsteinTerm m (r - 1) p - bernsteinTerm m r p) =
        (Nat.choose (m + 1) r : ℝ) * ((r : ℝ) * p ^ (r - 1)) * (1 - p) ^ (m + 1 - r) +
        (Nat.choose (m + 1) r : ℝ) * p ^ r *
          (((m + 1 - r : ℕ) : ℝ) * (1 - p) ^ (m + 1 - r - 1) * (-1)) := by
    unfold bernsteinTerm
    have hr_eq : (r - 1) + 1 = r := by omega
    have hsub1 : m + 1 - r = m - (r - 1) := by omega
    have hsub2 : m + 1 - r - 1 = m - r := by omega
    have habsL := choose_absorb_left m (r - 1)
    rw [hr_eq] at habsL
    have habsR := choose_absorb_right hrm
    rw [hsub2]
    calc
      ((m + 1 : ℕ) : ℝ) *
          ((Nat.choose m (r - 1) : ℝ) * p ^ (r - 1) * (1 - p) ^ (m - (r - 1)) -
            (Nat.choose m r : ℝ) * p ^ r * (1 - p) ^ (m - r))
        = (((m + 1 : ℕ) : ℝ) * (Nat.choose m (r - 1) : ℝ)) * p ^ (r - 1) * (1 - p) ^ (m - (r - 1)) -
          (((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ)) * p ^ r * (1 - p) ^ (m - r) := by ring
      _ = ((Nat.choose (m + 1) r : ℝ) * ((r : ℕ) : ℝ)) * p ^ (r - 1) * (1 - p) ^ (m - (r - 1)) -
          ((Nat.choose (m + 1) r : ℝ) * ((m + 1 - r : ℕ) : ℝ)) * p ^ r * (1 - p) ^ (m - r) := by
            rw [habsL, habsR]
      _ = (Nat.choose (m + 1) r : ℝ) * ((r : ℝ) * p ^ (r - 1)) * (1 - p) ^ (m + 1 - r) +
          (Nat.choose (m + 1) r : ℝ) * p ^ r *
            (((m + 1 - r : ℕ) : ℝ) * (1 - p) ^ (m - r) * (-1)) := by
            rw [hsub1]; ring
  unfold bernsteinTerm at heq
  rw [heq]
  exact hmul

/-- Derivative of the top term `r = m + 1`. -/
lemma hasDerivAt_bernstein_top (m : ℕ) (p : ℝ) :
    HasDerivAt (fun x => bernsteinTerm (m + 1) (m + 1) x)
      (((m + 1 : ℕ) : ℝ) * bernsteinTerm m m p) p := by
  unfold bernsteinTerm
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul]
  simpa [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) p

/-- Derivative of the tail binomial sum equals `(m + 1) * bernsteinTerm m j p`. -/
lemma hasDerivAt_tail_bernstein {m j : ℕ} (hj : j ≤ m) (p : ℝ) :
    HasDerivAt (fun x => ∑ r ∈ Finset.Icc (j + 1) (m + 1), bernsteinTerm (m + 1) r x)
      (((m + 1 : ℕ) : ℝ) * bernsteinTerm m j p) p := by
  have hsplit : Finset.Icc (j + 1) (m + 1) = insert (m + 1) (Finset.Icc (j + 1) m) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc (j + 1) m := by
    simp only [Finset.mem_Icc]
    omega
  have hfn_eq :
      (fun x => ∑ r ∈ Finset.Icc (j + 1) (m + 1), bernsteinTerm (m + 1) r x) =
      (fun x => bernsteinTerm (m + 1) (m + 1) x +
        ∑ r ∈ Finset.Icc (j + 1) m, bernsteinTerm (m + 1) r x) := by
    funext x
    rw [hsplit, Finset.sum_insert hnotmem]
  rw [hfn_eq]
  have hsum_deriv :
      HasDerivAt (fun x => ∑ r ∈ Finset.Icc (j + 1) m, bernsteinTerm (m + 1) r x)
        (∑ r ∈ Finset.Icc (j + 1) m,
          ((m + 1 : ℕ) : ℝ) * (bernsteinTerm m (r - 1) p - bernsteinTerm m r p)) p := by
    apply HasDerivAt.fun_sum
    intro r hr
    rw [Finset.mem_Icc] at hr
    exact hasDerivAt_bernstein_interior (by omega) hr.2 p
  have hcomb := (hasDerivAt_bernstein_top m p).fun_add hsum_deriv
  have heq :
      ((m + 1 : ℕ) : ℝ) * bernsteinTerm m j p =
        ((m + 1 : ℕ) : ℝ) * bernsteinTerm m m p +
          ∑ r ∈ Finset.Icc (j + 1) m,
            ((m + 1 : ℕ) : ℝ) * (bernsteinTerm m (r - 1) p - bernsteinTerm m r p) := by
    rw [← Finset.mul_sum, sum_Icc_sub (fun k => bernsteinTerm m k p) hj]
    ring
  rw [heq]
  exact hcomb

/-- Continuity of `bernsteinTerm m j`. -/
lemma continuous_bernsteinTerm (m j : ℕ) : Continuous (bernsteinTerm m j) := by
  unfold bernsteinTerm
  fun_prop

/-- Exact integral identity (order-statistic / Beta-Binomial tail formula). -/
theorem betaBinomWeight_eq_tail_sum {m j : ℕ} (hj : j ≤ m) {pmax : ℝ} (hp : pmax ≠ 0) :
    betaBinomWeight m j pmax =
      (∑ r ∈ Finset.Icc (j + 1) (m + 1),
        (Nat.choose (m + 1) r : ℝ) * pmax ^ r * (1 - pmax) ^ (m + 1 - r)) /
      (((m + 1 : ℕ) : ℝ) * pmax) := by
  unfold betaBinomWeight
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm1_pos
  let F : ℝ → ℝ := fun x =>
    ((m + 1 : ℕ) : ℝ)⁻¹ * (∑ r ∈ Finset.Icc (j + 1) (m + 1), bernsteinTerm (m + 1) r x)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) pmax, HasDerivAt F (bernsteinTerm m j x) x := by
    intro x _
    have hd := HasDerivAt.const_mul (((m + 1 : ℕ) : ℝ)⁻¹) (hasDerivAt_tail_bernstein hj x)
    have heq :
        bernsteinTerm m j x =
          ((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * bernsteinTerm m j x) := by
      field_simp [hm1_ne]
    rw [heq]
    exact hd
  have hint : IntervalIntegrable (bernsteinTerm m j) volume 0 pmax :=
    (continuous_bernsteinTerm m j).intervalIntegrable 0 pmax
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have hsum0 : ∑ r ∈ Finset.Icc (j + 1) (m + 1), bernsteinTerm (m + 1) r 0 = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_Icc] at hr
      unfold bernsteinTerm
      have hr0 : r ≠ 0 := by omega
      simp [zero_pow hr0]
    rw [hsum0, mul_zero]
  rw [hftc, hF0, sub_zero]
  dsimp only [F, bernsteinTerm]
  field_simp [hm1_ne, hp]

/-- Nonnegativity of `bernsteinTerm` on `[0, 1]`. -/
lemma bernsteinTerm_nonneg {m j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernsteinTerm m j p := by
  unfold bernsteinTerm
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

/-- Nonnegativity of `betaBinomWeight` for `pmax ∈ (0, 1]`. -/
lemma betaBinomWeight_nonneg {m j : ℕ} {pmax : ℝ} (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    0 ≤ betaBinomWeight m j pmax := by
  unfold betaBinomWeight
  apply div_nonneg _ (le_of_lt hp0)
  apply intervalIntegral.integral_nonneg (le_of_lt hp0)
  intro p hp
  exact bernsteinTerm_nonneg hp.1 (le_trans hp.2 hp1)

/-- Monotonicity: `betaBinomWeight m j pmax` is non-increasing in `j ∈ {0, ..., m}`. -/
theorem betaBinomWeight_antitone {m j j' : ℕ} (hjj' : j ≤ j') (hj'm : j' ≤ m)
    {pmax : ℝ} (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    betaBinomWeight m j' pmax ≤ betaBinomWeight m j pmax := by
  rw [betaBinomWeight_eq_tail_sum hj'm (ne_of_gt hp0),
      betaBinomWeight_eq_tail_sum (le_trans hjj' hj'm) (ne_of_gt hp0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro r _ _
    have h1p : 0 ≤ 1 - pmax := by linarith
    positivity

/-- Binomial sum identity for `bernsteinTerm`. -/
lemma sum_bernsteinTerm_eq_one (m : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (m + 1), bernsteinTerm m j p = 1 := by
  have h := add_pow p (1 - p) m
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  unfold bernsteinTerm
  ring

/-- Normalization: `betaBinomWeight m j pmax` sums to `1` over `j ∈ {0, ..., m}`. -/
theorem betaBinomWeight_sum_eq_one (m : ℕ) {pmax : ℝ} (hp0 : pmax ≠ 0) :
    ∑ j ∈ Finset.range (m + 1), betaBinomWeight m j pmax = 1 := by
  unfold betaBinomWeight
  rw [← Finset.sum_div]
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [sum_bernsteinTerm_eq_one]
    simp [hp0]
  · intro j _
    exact (continuous_bernsteinTerm m j).intervalIntegrable 0 pmax

/-- Upper bound on the zero weight: `a_0 ≤ 1 / ((m + 1) * pmax)`. -/
theorem betaBinomWeight_zero_le (m : ℕ) {pmax : ℝ} (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    betaBinomWeight m 0 pmax ≤ 1 / (((m + 1 : ℕ) : ℝ) * pmax) := by
  rw [betaBinomWeight_eq_tail_sum (Nat.zero_le m) (ne_of_gt hp0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : Finset.Icc 1 (m + 1) ⊆ Finset.range (m + 2) := by
    intro r hr
    simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢
    omega
  calc
    ∑ r ∈ Finset.Icc 1 (m + 1),
        (Nat.choose (m + 1) r : ℝ) * pmax ^ r * (1 - pmax) ^ (m + 1 - r)
      ≤ ∑ r ∈ Finset.range (m + 2),
          (Nat.choose (m + 1) r : ℝ) * pmax ^ r * (1 - pmax) ^ (m + 1 - r) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro r _ _
        have h1p : 0 ≤ 1 - pmax := by linarith
        positivity
    _ = 1 := sum_bernsteinTerm_eq_one (m + 1) pmax

/-- Exact modular lower bound for positive multiples of `q` (`j ≡ 0 mod q, j ≥ q`). -/
theorem betaBinomWeight_mod_zero_ge {m q : ℕ} (hq : 0 < q) {pmax : ℝ}
    (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    (1 / (q : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * pmax) ≤
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j % q = 0 ∧ q ≤ j),
        betaBinomWeight m j pmax := by
  let s_all := Finset.range (m + 1)
  let s_lt := s_all.filter (fun j => j < q)
  let s_ge := s_all.filter (fun j => q ≤ j)
  let s_mod := s_all.filter (fun j => j % q = 0 ∧ q ≤ j)
  have hsplit : ∑ j ∈ s_all, betaBinomWeight m j pmax =
      (∑ j ∈ s_lt, betaBinomWeight m j pmax) + (∑ j ∈ s_ge, betaBinomWeight m j pmax) := by
    have h := Finset.sum_filter_add_sum_filter_not s_all (fun j => j < q)
      (fun j => betaBinomWeight m j pmax)
    have hnot : s_all.filter (fun j => ¬ j < q) = s_ge := by
      ext j; simp only [s_ge, Finset.mem_filter, not_lt]
    rw [hnot] at h
    exact h.symm
  -- Step 1: ∑_{j < q} a_j ≤ q * a_0
  have hlt_bound : ∑ j ∈ s_lt, betaBinomWeight m j pmax ≤ (q : ℝ) * betaBinomWeight m 0 pmax := by
    calc
      ∑ j ∈ s_lt, betaBinomWeight m j pmax
        ≤ ∑ _ ∈ s_lt, betaBinomWeight m 0 pmax := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [s_lt, s_all, Finset.mem_filter, Finset.mem_range] at hj
          exact betaBinomWeight_antitone (Nat.zero_le j) (by omega) hp0 hp1
      _ = (s_lt.card : ℝ) * betaBinomWeight m 0 pmax := by simp
      _ ≤ (q : ℝ) * betaBinomWeight m 0 pmax := by
          apply mul_le_mul_of_nonneg_right _ (betaBinomWeight_nonneg hp0 hp1)
          have hsub : s_lt ⊆ Finset.range q := by
            intro j hj
            simp only [s_lt, Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  -- Step 2: ∑_{j ≥ q} a_j ≤ q * ∑_{k ∈ s_mod} a_k
  let g : ℕ → ℕ := fun j => (j / q) * q
  have hmaps : ∀ j ∈ s_ge, g j ∈ s_mod := by
    intro j hj
    simp only [s_ge, s_mod, s_all, Finset.mem_filter, Finset.mem_range] at hj ⊢
    dsimp only [g]
    refine ⟨?_, ?_, ?_⟩
    · have hle : (j / q) * q ≤ j := Nat.div_mul_le_self j q
      omega
    · exact Nat.mul_mod_left (j / q) q
    · have hpos : 1 ≤ j / q := Nat.div_pos hj.2 hq
      nlinarith
  have hge_bound :
      ∑ j ∈ s_ge, betaBinomWeight m j pmax ≤
        (q : ℝ) * ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [s_mod, s_all, Finset.mem_filter, Finset.mem_range] at hk
    calc
      ∑ j ∈ s_ge.filter (fun j => g j = k), betaBinomWeight m j pmax
        ≤ ∑ _ ∈ s_ge.filter (fun j => g j = k), betaBinomWeight m k pmax := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [s_ge, s_all, Finset.mem_filter, Finset.mem_range] at hj
          have hkj : k ≤ j := by
            rw [← hj.2]
            exact Nat.div_mul_le_self j q
          exact betaBinomWeight_antitone hkj (by omega) hp0 hp1
      _ = ((s_ge.filter (fun j => g j = k)).card : ℝ) * betaBinomWeight m k pmax := by simp
      _ ≤ (q : ℝ) * betaBinomWeight m k pmax := by
          apply mul_le_mul_of_nonneg_right _ (betaBinomWeight_nonneg hp0 hp1)
          have hsub : s_ge.filter (fun j => g j = k) ⊆ Finset.Ico k (k + q) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
            have hdiv := Nat.div_add_mod j q
            have hmod := Nat.mod_lt j hq
            have hgj : q * (j / q) = k := by
              have := hj.2
              dsimp only [g] at this
              linarith
            omega
          have hcard : (s_ge.filter (fun j => g j = k)).card ≤ q := by
            calc (s_ge.filter (fun j => g j = k)).card
                ≤ (Finset.Ico k (k + q)).card := Finset.card_le_card hsub
              _ = q := by simp
          exact_mod_cast hcard
  -- Step 3: Combine 1 = ∑_{j < q} + ∑_{j ≥ q} ≤ q * a_0 + q * ∑_{k ∈ s_mod} a_k
  have h1 : (1 : ℝ) ≤ (q : ℝ) * betaBinomWeight m 0 pmax +
      (q : ℝ) * ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    have hsum1 := betaBinomWeight_sum_eq_one m (ne_of_gt hp0)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have ha0 := betaBinomWeight_zero_le m hp0 hp1
  have hdiv_step : (1 / (q : ℝ)) - betaBinomWeight m 0 pmax ≤
      ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    rw [sub_le_iff_le_add]
    have hmul : (1 : ℝ) ≤ (q : ℝ) * ((∑ k ∈ s_mod, betaBinomWeight m k pmax) +
        betaBinomWeight m 0 pmax) := by linarith
    exact (div_le_iff₀ hq_pos).mpr (by linarith)
  linarith

/-- Exact modular lower bound for any nonzero residue `0 < r < q` (shifted-residue version). -/
theorem betaBinomWeight_mod_res_ge {m q r : ℕ} (hr0 : 0 < r) (hrq : r < q) {pmax : ℝ}
    (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    (1 / (q : ℝ)) - 1 / (((m + 1 : ℕ) : ℝ) * pmax) ≤
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j % q = r),
        betaBinomWeight m j pmax := by
  have hq : 0 < q := by omega
  let s_all := Finset.range (m + 1)
  let s_lt := s_all.filter (fun j => j < r)
  let s_ge := s_all.filter (fun j => r ≤ j)
  let s_mod := s_all.filter (fun j => j % q = r)
  have hsplit : ∑ j ∈ s_all, betaBinomWeight m j pmax =
      (∑ j ∈ s_lt, betaBinomWeight m j pmax) + (∑ j ∈ s_ge, betaBinomWeight m j pmax) := by
    have h := Finset.sum_filter_add_sum_filter_not s_all (fun j => j < r)
      (fun j => betaBinomWeight m j pmax)
    have hnot : s_all.filter (fun j => ¬ j < r) = s_ge := by
      ext j; simp only [s_ge, Finset.mem_filter, not_lt]
    rw [hnot] at h
    exact h.symm
  have hlt_bound : ∑ j ∈ s_lt, betaBinomWeight m j pmax ≤ (q : ℝ) * betaBinomWeight m 0 pmax := by
    calc
      ∑ j ∈ s_lt, betaBinomWeight m j pmax
        ≤ ∑ _ ∈ s_lt, betaBinomWeight m 0 pmax := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [s_lt, s_all, Finset.mem_filter, Finset.mem_range] at hj
          exact betaBinomWeight_antitone (Nat.zero_le j) (by omega) hp0 hp1
      _ = (s_lt.card : ℝ) * betaBinomWeight m 0 pmax := by simp
      _ ≤ (q : ℝ) * betaBinomWeight m 0 pmax := by
          apply mul_le_mul_of_nonneg_right _ (betaBinomWeight_nonneg hp0 hp1)
          have hsub : s_lt ⊆ Finset.range q := by
            intro j hj
            simp only [s_lt, Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  let g : ℕ → ℕ := fun j => r + ((j - r) / q) * q
  have hmaps : ∀ j ∈ s_ge, g j ∈ s_mod := by
    intro j hj
    simp only [s_ge, s_mod, s_all, Finset.mem_filter, Finset.mem_range] at hj ⊢
    dsimp only [g]
    refine ⟨?_, ?_⟩
    · have hle : ((j - r) / q) * q ≤ j - r := Nat.div_mul_le_self (j - r) q
      omega
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrq]
  have hge_bound :
      ∑ j ∈ s_ge, betaBinomWeight m j pmax ≤
        (q : ℝ) * ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    simp only [s_mod, s_all, Finset.mem_filter, Finset.mem_range] at hk
    calc
      ∑ j ∈ s_ge.filter (fun j => g j = k), betaBinomWeight m j pmax
        ≤ ∑ _ ∈ s_ge.filter (fun j => g j = k), betaBinomWeight m k pmax := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [s_ge, s_all, Finset.mem_filter, Finset.mem_range] at hj
          have hkj : k ≤ j := by
            rw [← hj.2]
            dsimp only [g]
            have hle := Nat.div_mul_le_self (j - r) q
            omega
          exact betaBinomWeight_antitone hkj (by omega) hp0 hp1
      _ = ((s_ge.filter (fun j => g j = k)).card : ℝ) * betaBinomWeight m k pmax := by simp
      _ ≤ (q : ℝ) * betaBinomWeight m k pmax := by
          apply mul_le_mul_of_nonneg_right _ (betaBinomWeight_nonneg hp0 hp1)
          have hsub : s_ge.filter (fun j => g j = k) ⊆ Finset.Ico k (k + q) := by
            intro j hj
            simp only [s_ge, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
            have hdiv := Nat.div_add_mod (j - r) q
            have hmod := Nat.mod_lt (j - r) hq
            have hgj : r + q * ((j - r) / q) = k := by
              have := hj.2
              dsimp only [g] at this
              linarith
            omega
          have hcard : (s_ge.filter (fun j => g j = k)).card ≤ q := by
            calc (s_ge.filter (fun j => g j = k)).card
                ≤ (Finset.Ico k (k + q)).card := Finset.card_le_card hsub
              _ = q := by simp
          exact_mod_cast hcard
  have h1 : (1 : ℝ) ≤ (q : ℝ) * betaBinomWeight m 0 pmax +
      (q : ℝ) * ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    have hsum1 := betaBinomWeight_sum_eq_one m (ne_of_gt hp0)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have ha0 := betaBinomWeight_zero_le m hp0 hp1
  have hdiv_step : (1 / (q : ℝ)) - betaBinomWeight m 0 pmax ≤
      ∑ k ∈ s_mod, betaBinomWeight m k pmax := by
    rw [sub_le_iff_le_add]
    exact (div_le_iff₀ hq_pos).mpr (by linarith)
  linarith


/-! ### Part 2: Greedy Davenport Peeling Lemma -/

/--
**Greedy Davenport Peeling Lemma.**
Given a finite coordinate set `A`, a finite pool `B`, vectors `w : β → α → ZMod q`, and a
Davenport-constant hypothesis `hDav` with real slope `C` (corresponding to
`D((ZMod q)^|A|) - 1 ≤ C * |A|`), there exists a zero-sum subset `S_B ⊆ B` of size at least
`|B| - C * |A|`. In particular, whenever `C * |A| < |B|`, `S_B` is nonempty.
-/
theorem davenport_peeling {α β : Type*} [DecidableEq α] [DecidableEq β]
    {q : ℕ} {C : ℝ} (A : Finset α) (B : Finset β) (w : β → α → ZMod q)
    (hDav : ∀ T : Finset β, C * (A.card : ℝ) < (T.card : ℝ) →
      ∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ A, ∑ u ∈ U, w u v = 0) :
    ∃ S_B ⊆ B, (∀ v ∈ A, ∑ u ∈ S_B, w u v = 0) ∧
      (B.card : ℝ) - C * (A.card : ℝ) ≤ (S_B.card : ℝ) := by
  -- Strong induction on `n = B.card`
  suffices h : ∀ n : ℕ, ∀ B : Finset β, B.card = n →
      ∃ S_B ⊆ B, (∀ v ∈ A, ∑ u ∈ S_B, w u v = 0) ∧
        (B.card : ℝ) - C * (A.card : ℝ) ≤ (S_B.card : ℝ) from
    h B.card B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    by_cases hgt : C * (A.card : ℝ) < (B.card : ℝ)
    · obtain ⟨U, hUB, hUne, hUzero⟩ := hDav B hgt
      have hlt : (B \ U).card < n := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hUB]
        have hUpos : 0 < U.card := Finset.Nonempty.card_pos hUne
        have hUle : U.card ≤ B.card := Finset.card_le_card hUB
        omega
      obtain ⟨S', hS'sub, hS'zero, hS'card⟩ := ih (B \ U).card hlt (B \ U) rfl
      refine ⟨S' ∪ U, ?_, ?_, ?_⟩
      · exact Finset.union_subset (hS'sub.trans Finset.sdiff_subset) hUB
      · intro v hv
        have hdisj : Disjoint S' U :=
          Finset.disjoint_of_subset_left hS'sub disjoint_sdiff_self_left
        rw [Finset.sum_union hdisj, hS'zero v hv, hUzero v hv, add_zero]
      · have hdisj : Disjoint S' U :=
          Finset.disjoint_of_subset_left hS'sub disjoint_sdiff_self_left
        have hcard_union : (S' ∪ U).card = S'.card + U.card := Finset.card_union_of_disjoint hdisj
        have hcard_B : (B \ U).card + U.card = B.card := Finset.card_sdiff_add_card_eq_card hUB
        have h1 : ((S' ∪ U).card : ℝ) = (S'.card : ℝ) + (U.card : ℝ) := by exact_mod_cast hcard_union
        have h2 : ((B \ U).card : ℝ) + (U.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hcard_B
        linarith
    · refine ⟨∅, Finset.empty_subset B, ?_, ?_⟩
      · intro v _; simp
      · push Not at hgt
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith


/-! ### Part 3: Probabilistic Averaging, Induced Subgraph Extraction & Complete Theorem 1 -/

/-- Degree of `v` inside the induced subgraph `H[F]`. -/
def inducedDeg {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (F : Finset V) (v : V) : ℕ :=
  (F.filter (H.Adj v)).card

/-- Bridge lemma: `inducedDeg H F v` equals Mathlib's `(H.induce (F : Set V)).degree ⟨v, hv⟩`. -/
lemma inducedDeg_eq_induce_degree {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (F : Finset V) {v : V} (hv : v ∈ F) :
    (H.induce (F : Set V)).degree ⟨v, hv⟩ = inducedDeg H F v := by
  classical
  rw [SimpleGraph.degree]
  unfold inducedDeg
  apply Finset.card_bij (fun (w : ↑(F : Set V)) _ => w.1)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ h
    exact Subtype.ext h
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hu.2

/-- Uniform-`p` subset weight on `A ⊆ L`. -/
noncomputable def subsetWeight {V : Type*} (L : Finset V) (pmax : ℝ) (A : Finset V) : ℝ :=
  (∫ p in (0 : ℝ)..pmax, p ^ A.card * (1 - p) ^ (L.card - A.card)) / pmax

/-- Integrand identity: `∑_{A ⊆ L} p^|A| (1 - p)^(|L| - |A|) = 1`. -/
lemma sum_powerset_bernstein {V : Type*} [DecidableEq V] (L : Finset V) (p : ℝ) :
    ∑ A ∈ L.powerset, p ^ A.card * (1 - p) ^ (L.card - A.card) = 1 := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hxs
      have h1 :
          ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ ((insert x s).card - A.card) =
            (1 - p) * ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        have hsub : (insert x s).card - A.card = (s.card - A.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have h2 :
          ∑ A ∈ s.powerset.image (insert x), p ^ A.card * (1 - p) ^ ((insert x s).card - A.card) =
            p * ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ (s.card - A.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro A hA
          have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
          have hcA : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxA
          rw [hcard, hcA, Nat.add_sub_add_right, pow_succ]
          ring
        · intro A hA B hB hab
          have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hxs (Finset.mem_powerset.mp hB h)
          have h := congrArg (fun t => t.erase x) hab
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rw [Finset.mem_image] at hAim
      obtain ⟨B, _, rfl⟩ := hAim
      exact hxs (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Integrand identity: `∑_{A ⊆ L} |A| * p^|A| (1 - p)^(|L| - |A|) = p * |L|`. -/
lemma sum_powerset_card_bernstein {V : Type*} [DecidableEq V] (L : Finset V) (p : ℝ) :
    ∑ A ∈ L.powerset, (A.card : ℝ) * (p ^ A.card * (1 - p) ^ (L.card - A.card)) =
      p * (L.card : ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hxs
      have h1 :
          ∑ A ∈ s.powerset, (A.card : ℝ) * (p ^ A.card * (1 - p) ^ ((insert x s).card - A.card)) =
            (1 - p) * ∑ A ∈ s.powerset,
              (A.card : ℝ) * (p ^ A.card * (1 - p) ^ (s.card - A.card)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        have hsub : (insert x s).card - A.card = (s.card - A.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have h2 :
          ∑ A ∈ s.powerset.image (insert x),
              (A.card : ℝ) * (p ^ A.card * (1 - p) ^ ((insert x s).card - A.card)) =
            p * (∑ A ∈ s.powerset, (A.card : ℝ) * (p ^ A.card * (1 - p) ^ (s.card - A.card))) +
            p * (∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ (s.card - A.card)) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro A hA
          have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
          have hcA : (insert x A).card = A.card + 1 := Finset.card_insert_of_notMem hxA
          rw [hcard, hcA, Nat.add_sub_add_right, pow_succ]
          push_cast
          ring
        · intro A hA B hB hab
          have hxA : x ∉ A := fun h => hxs (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hxs (Finset.mem_powerset.mp hB h)
          have h := congrArg (fun t => t.erase x) hab
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h
      rw [h1, h2, ih, sum_powerset_bernstein, hcard]
      push_cast
      ring
    · rw [Finset.disjoint_left]
      intro A hA hAim
      rw [Finset.mem_image] at hAim
      obtain ⟨B, _, rfl⟩ := hAim
      exact hxs (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Marginalizing `L.powerset` onto a subset `N ⊆ L` yields the binomial polynomial on `N`. -/
lemma sum_powerset_marginal {V : Type*} [DecidableEq V] {L N : Finset V} (hNL : N ⊆ L)
    (P : ℕ → Prop) [DecidablePred P] (p : ℝ) :
    ∑ A ∈ L.powerset.filter (fun A => P (A ∩ N).card),
        p ^ A.card * (1 - p) ^ (L.card - A.card) =
      ∑ j ∈ (Finset.range (N.card + 1)).filter P, bernsteinTerm N.card j p := by
  -- Step 1: Factor L.powerset.filter (P |A ∩ N|) via bijection with (N.powerset.filter P) ×ˢ (L\N).powerset
  have hbij :
      ∑ A ∈ L.powerset.filter (fun A => P (A ∩ N).card),
          p ^ A.card * (1 - p) ^ (L.card - A.card) =
        ∑ x ∈ (N.powerset.filter (fun A₁ => P A₁.card)) ×ˢ (L \ N).powerset,
          (p ^ x.1.card * (1 - p) ^ (N.card - x.1.card)) *
            (p ^ x.2.card * (1 - p) ^ ((L \ N).card - x.2.card)) := by
    apply Finset.sum_bij (fun A _ => (A ∩ N, A \ N))
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨⟨Finset.inter_subset_right, hA.2⟩, Finset.sdiff_subset_sdiff hA.1 (Subset.refl N)⟩
    · intro A₁ _ A₂ _ h
      have h1 : A₁ ∩ N = A₂ ∩ N := congrArg Prod.fst h
      have h2 : A₁ \ N = A₂ \ N := congrArg Prod.snd h
      have hrec : ∀ S : Finset V, (S ∩ N) ∪ (S \ N) = S := by
        intro S; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← hrec A₁, ← hrec A₂, h1, h2]
    · intro x hx
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hx
      refine ⟨x.1 ∪ x.2, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        have hsub : x.1 ∪ x.2 ⊆ L :=
          Finset.union_subset (hx.1.1.trans hNL) (hx.2.trans Finset.sdiff_subset)
        have hinter : (x.1 ∪ x.2) ∩ N = x.1 := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hv | hv, hvN⟩
            · exact hv
            · exact absurd hvN (Finset.mem_sdiff.mp (hx.2 hv)).2
          · intro hv
            exact ⟨Or.inl hv, hx.1.1 hv⟩
        exact ⟨hsub, by rw [hinter]; exact hx.1.2⟩
      · apply Prod.ext
        · ext v
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hv | hv, hvN⟩
            · exact hv
            · exact absurd hvN (Finset.mem_sdiff.mp (hx.2 hv)).2
          · intro hv
            exact ⟨Or.inl hv, hx.1.1 hv⟩
        · ext v
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hv | hv, hvN⟩
            · exact absurd (hx.1.1 hv) hvN
            · exact hv
          · intro hv
            exact ⟨Or.inr hv, (Finset.mem_sdiff.mp (hx.2 hv)).2⟩
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      have hdisj : Disjoint (A ∩ N) (A \ N) :=
        Finset.disjoint_left.mpr fun v hv1 hv2 =>
          (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).2
      have hunion : (A ∩ N) ∪ (A \ N) = A := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hAc : A.card = (A ∩ N).card + (A \ N).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hLc : L.card = N.card + (L \ N).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hNL]
      have hc1 : (A ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
      have hc2 : (A \ N).card ≤ (L \ N).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff hA.1 (Subset.refl N))
      have hsub : L.card - A.card = (N.card - (A ∩ N).card) + ((L \ N).card - (A \ N).card) := by
        omega
      rw [hsub, hAc, pow_add, pow_add]
      ring
  rw [hbij, Finset.sum_product]
  dsimp only
  simp_rw [← Finset.mul_sum, sum_powerset_bernstein, mul_one]
  -- Step 2: Group A₁ ∈ N.powerset.filter (P A₁.card) by cardinality j = A₁.card
  have hmaps : ∀ A₁ ∈ N.powerset.filter (fun A₁ => P A₁.card),
      A₁.card ∈ (Finset.range (N.card + 1)).filter P := by
    intro A₁ hA₁
    rw [Finset.mem_filter, Finset.mem_powerset] at hA₁
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (Finset.card_le_card hA₁.1), hA₁.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  have hfib : (N.powerset.filter (fun A₁ => P A₁.card)).filter (fun A₁ => A₁.card = j) =
      N.powersetCard j := by
    ext A₁
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, _⟩, rfl⟩
      exact ⟨hsub, rfl⟩
    · rintro ⟨hsub, rfl⟩
      exact ⟨⟨hsub, hj.2⟩, rfl⟩
  rw [hfib]
  unfold bernsteinTerm
  calc
    ∑ A₁ ∈ N.powersetCard j, p ^ A₁.card * (1 - p) ^ (N.card - A₁.card)
      = ∑ _ ∈ N.powersetCard j, p ^ j * (1 - p) ^ (N.card - j) := by
        apply Finset.sum_congr rfl
        intro A₁ hA₁
        rw [(Finset.mem_powersetCard.mp hA₁).2]
    _ = ((N.powersetCard j).card : ℝ) * (p ^ j * (1 - p) ^ (N.card - j)) := by simp
    _ = (Nat.choose N.card j : ℝ) * p ^ j * (1 - p) ^ (N.card - j) := by
        rw [Finset.card_powersetCard]; ring

/-- Nonnegativity of `subsetWeight`. -/
lemma subsetWeight_nonneg {V : Type*} {L A : Finset V} {pmax : ℝ}
    (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) : 0 ≤ subsetWeight L pmax A := by
  unfold subsetWeight
  apply div_nonneg _ (le_of_lt hp0)
  apply intervalIntegral.integral_nonneg (le_of_lt hp0)
  intro p hp
  have h1p : 0 ≤ 1 - p := by linarith [hp.2]
  have hp' : 0 ≤ p := hp.1
  positivity

/-- Total subset weight equals `1`. -/
lemma sum_subsetWeight_eq_one {V : Type*} [DecidableEq V] (L : Finset V)
    {pmax : ℝ} (hp0 : pmax ≠ 0) :
    ∑ A ∈ L.powerset, subsetWeight L pmax A = 1 := by
  unfold subsetWeight
  rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum]
  · simp_rw [sum_powerset_bernstein]
    simp [hp0]
  · intro A _
    exact (by fun_prop : Continuous fun p : ℝ => p ^ A.card * (1 - p) ^ (L.card - A.card)).intervalIntegrable 0 pmax

/-- Expected size of `A ⊆ L` under uniform `p ∈ [0, pmax]` is `(pmax / 2) * |L|`. -/
lemma expected_subset_card {V : Type*} [DecidableEq V] (L : Finset V)
    {pmax : ℝ} (hp0 : pmax ≠ 0) :
    ∑ A ∈ L.powerset, subsetWeight L pmax A * (A.card : ℝ) = (pmax / 2) * (L.card : ℝ) := by
  have hrew : ∀ A : Finset V,
      subsetWeight L pmax A * (A.card : ℝ) =
        (∫ p in (0 : ℝ)..pmax, (A.card : ℝ) * (p ^ A.card * (1 - p) ^ (L.card - A.card))) / pmax := by
    intro A
    unfold subsetWeight
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hrew]
  rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum]
  · simp_rw [sum_powerset_card_bernstein]
    rw [intervalIntegral.integral_mul_const]
    have hint_id : ∫ p in (0 : ℝ)..pmax, p = pmax ^ 2 / 2 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) pmax, HasDerivAt (fun t : ℝ => (2 : ℝ)⁻¹ * t ^ 2) x x := by
        intro x _
        have h := HasDerivAt.const_mul ((2 : ℝ)⁻¹) (hasDerivAt_pow 2 x)
        have heq : (2 : ℝ)⁻¹ * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = x := by norm_num; ring
        rw [heq] at h
        exact h
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable 0 pmax)
      simpa [div_eq_inv_mul] using hftc
    rw [hint_id]
    field_simp [hp0]
  · intro A _
    exact (by fun_prop : Continuous fun p : ℝ =>
      (A.card : ℝ) * (p ^ A.card * (1 - p) ^ (L.card - A.card))).intervalIntegrable 0 pmax

/-- Marginal probability that `u ∈ R` has `deg_A(u) ≡ 0 (mod q)` and `deg_A(u) ≥ q`. -/
lemma expected_vertex_good {V : Type*} [DecidableEq V] {L N : Finset V} (hNL : N ⊆ L)
    {q : ℕ} (hq : 0 < q) {pmax : ℝ} (hp0 : 0 < pmax) (hp1 : pmax ≤ 1) :
    (1 / (q : ℝ)) - 1 / (((N.card + 1 : ℕ) : ℝ) * pmax) ≤
      ∑ A ∈ L.powerset.filter (fun A => (A ∩ N).card % q = 0 ∧ q ≤ (A ∩ N).card),
        subsetWeight L pmax A := by
  unfold subsetWeight
  rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum]
  · simp_rw [sum_powerset_marginal hNL (fun j => j % q = 0 ∧ q ≤ j)]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_div]
      exact betaBinomWeight_mod_zero_ge hq hp0 hp1
    · intro j _
      exact (continuous_bernsteinTerm N.card j).intervalIntegrable 0 pmax
  · intro A _
    exact (by fun_prop : Continuous fun p : ℝ => p ^ A.card * (1 - p) ^ (L.card - A.card)).intervalIntegrable 0 pmax

/-- Finite weighted averaging principle: if `∑ w(i) = 1` (`w ≥ 0`) and `M ≤ ∑ w(i) f(i)`,
then there exists `i` with `M ≤ f(i)`. -/
lemma exists_ge_of_weighted_avg {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) {M : ℝ}
    (havg : M ≤ ∑ i ∈ s, w i * f i) :
    ∃ i ∈ s, M ≤ f i := by
  by_contra h
  push Not at h
  have hne : ∃ i ∈ s, 0 < w i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ s, w i = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw_nonneg i hi)
    linarith
  obtain ⟨i₀, hi₀, hw₀⟩ := hne
  have hstrict : ∑ i ∈ s, w i * f i < ∑ i ∈ s, w i * M := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (le_of_lt (h i hi)) (hw_nonneg i hi)
    · exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (h i₀ hi₀) hw₀⟩
  rw [← Finset.sum_mul, hw_sum, one_mul] at hstrict
  linarith

/--
**Core Theorem 1 (Parametric Uniform-`p` Margin Bound).**
For any `pmax ∈ (0, 1]` such that the margin `M := 1/q - 1/((δ+1) * pmax) - C * pmax / 2`
is strictly positive, `H` contains a nonempty induced subgraph `F ⊆ L ∪ R` with every vertex
having degree in `F` divisible by `q` and at least `q`, and
`|R| * M + q ≤ |F|`.
-/
theorem bipartite_induced_afk_margin {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Finset V) (q δ : ℕ) (C pmax : ℝ)
    (hq : 2 ≤ q) (hC : 0 ≤ C) (hp0 : 0 < pmax) (hp1 : pmax ≤ 1)
    (hDisj : Disjoint L R)
    (hBipL : ∀ u ∈ L, ∀ v ∈ L, ¬ H.Adj u v)
    (hBipR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v)
    (hCard : L.card ≤ R.card)
    (hRne : R.Nonempty)
    (hDeg : ∀ u ∈ R, δ ≤ (L.filter (H.Adj u)).card)
    (hDav : ∀ (A : Finset V) (T : Finset V), C * (A.card : ℝ) < (T.card : ℝ) →
      ∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ A, ∑ u ∈ U, (if H.Adj u v then (1 : ZMod q) else 0) = 0)
    (hMargin : 0 < 1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) :
    ∃ F ⊆ L ∪ R, F.Nonempty ∧
      (∀ v ∈ F, q ≤ inducedDeg H F v ∧ q ∣ inducedDeg H F v) ∧
      (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) + (q : ℝ)
        ≤ (F.card : ℝ) := by
  have hq0 : 0 < q := by omega
  let B_of : Finset V → Finset V := fun A =>
    R.filter (fun u => (A.filter (H.Adj u)).card % q = 0 ∧ q ≤ (A.filter (H.Adj u)).card)
  -- Step 1: Lower bound expected |B(A)|
  have hEB :
      (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax)) ≤
        ∑ A ∈ L.powerset, subsetWeight L pmax A * ((B_of A).card : ℝ) := by
    have hswap :
        ∑ A ∈ L.powerset, subsetWeight L pmax A * ((B_of A).card : ℝ) =
          ∑ u ∈ R, ∑ A ∈ L.powerset.filter
              (fun A => (A ∩ L.filter (H.Adj u)).card % q = 0 ∧
                q ≤ (A ∩ L.filter (H.Adj u)).card),
            subsetWeight L pmax A := by
      have h1 : ∀ A ∈ L.powerset,
          subsetWeight L pmax A * ((B_of A).card : ℝ) =
            ∑ u ∈ R, if ((A ∩ L.filter (H.Adj u)).card % q = 0 ∧
                q ≤ (A ∩ L.filter (H.Adj u)).card) then subsetWeight L pmax A else 0 := by
        intro A hA
        have hAL : A ⊆ L := Finset.mem_powerset.mp hA
        have hinter_eq : ∀ u : V, A ∩ L.filter (H.Adj u) = A.filter (H.Adj u) := by
          intro u
          ext v
          simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨hvA, _, hadj⟩; exact ⟨hvA, hadj⟩
          · rintro ⟨hvA, hadj⟩; exact ⟨hvA, hAL hvA, hadj⟩
        simp_rw [hinter_eq]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter]
    rw [hswap]
    calc
      (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax))
        = ∑ _ ∈ R, (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ R, ∑ A ∈ L.powerset.filter
              (fun A => (A ∩ L.filter (H.Adj u)).card % q = 0 ∧
                q ≤ (A ∩ L.filter (H.Adj u)).card),
            subsetWeight L pmax A := by
          apply Finset.sum_le_sum
          intro u hu
          have hNuL : L.filter (H.Adj u) ⊆ L := Finset.filter_subset _ _
          have hdeg_u := hDeg u hu
          have hmon : 1 / ((((L.filter (H.Adj u)).card + 1 : ℕ) : ℝ) * pmax) ≤
              1 / (((δ + 1 : ℕ) : ℝ) * pmax) := by
            apply one_div_le_one_div_of_le (by positivity)
            apply mul_le_mul_of_nonneg_right _ (le_of_lt hp0)
            exact_mod_cast Nat.add_le_add_right hdeg_u 1
          have hgood := expected_vertex_good hNuL hq0 hp0 hp1
          linarith
  -- Step 2: Combine with expected C * |A|
  have hEA := expected_subset_card L (ne_of_gt hp0)
  have hCardR : (L.card : ℝ) ≤ (R.card : ℝ) := by exact_mod_cast hCard
  have hEcomb :
      (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) ≤
        ∑ A ∈ L.powerset, subsetWeight L pmax A * (((B_of A).card : ℝ) - C * (A.card : ℝ)) := by
    have hlin :
        ∑ A ∈ L.powerset, subsetWeight L pmax A * (((B_of A).card : ℝ) - C * (A.card : ℝ)) =
          (∑ A ∈ L.powerset, subsetWeight L pmax A * ((B_of A).card : ℝ)) -
            C * (∑ A ∈ L.powerset, subsetWeight L pmax A * (A.card : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro A _
      ring
    rw [hlin, hEA]
    have hCterm : C * ((pmax / 2) * (L.card : ℝ)) ≤ (R.card : ℝ) * (C * pmax / 2) := by
      have : C * (pmax / 2) ≥ 0 := by positivity
      nlinarith
    linarith
  -- Step 3: Extract a deterministic witness A ⊆ L
  obtain ⟨A, hAmem, hAgap⟩ := exists_ge_of_weighted_avg L.powerset
    (subsetWeight L pmax)
    (fun A => ((B_of A).card : ℝ) - C * (A.card : ℝ))
    (fun A _ => subsetWeight_nonneg hp0 hp1)
    (sum_subsetWeight_eq_one L (ne_of_gt hp0))
    hEcomb
  have hAL : A ⊆ L := Finset.mem_powerset.mp hAmem
  -- Step 4: Apply Greedy Davenport Peeling to B = B_of A
  let w : V → V → ZMod q := fun u v => if H.Adj u v then 1 else 0
  obtain ⟨S_B, hSBsub, hSBzero, hSBcard⟩ := davenport_peeling A (B_of A) w (hDav A)
  have hSBR : S_B ⊆ R := hSBsub.trans (Finset.filter_subset _ _)
  have hRpos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hRne
  have hSB_lb :
      (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) ≤
        (S_B.card : ℝ) := le_trans hAgap hSBcard
  have hSBne : S_B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hSB_lb
    have hpos : 0 < (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) :=
      mul_pos hRpos hMargin
    linarith
  -- Step 5: Prune isolated vertices of A
  let A' : Finset V := A.filter (fun v => 0 < (S_B.filter (H.Adj v)).card)
  let F : Finset V := A' ∪ S_B
  have hA'A : A' ⊆ A := Finset.filter_subset _ _
  have hA'L : A' ⊆ L := hA'A.trans hAL
  have hDisjA'SB : Disjoint A' S_B := Disjoint.mono hA'L hSBR hDisj
  refine ⟨F, Finset.union_subset (hA'L.trans Finset.subset_union_left)
      (hSBR.trans Finset.subset_union_right), ?_, ?_, ?_⟩
  · -- F is nonempty since S_B is nonempty
    obtain ⟨u₀, hu₀⟩ := hSBne
    exact ⟨u₀, Finset.mem_union_right A' hu₀⟩
  · -- Degree conditions for every v ∈ F
    intro v hv
    rcases Finset.mem_union.mp hv with hvA' | hvSB
    · -- Case v ∈ A' ⊆ L: all neighbors of v in F lie in S_B
      have hdeg_eq : F.filter (H.Adj v) = S_B.filter (H.Adj v) := by
        ext u
        simp only [F, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨huA' | huSB, hadj⟩
          · exact absurd hadj (hBipL v (hA'L hvA') u (hA'L huA'))
          · exact ⟨huSB, hadj⟩
        · rintro ⟨huSB, hadj⟩
          exact ⟨Or.inr huSB, hadj⟩
      unfold inducedDeg
      rw [hdeg_eq]
      have hpos_v : 0 < (S_B.filter (H.Adj v)).card := (Finset.mem_filter.mp hvA').2
      have hzero_v : ∑ u ∈ S_B, w u v = 0 := hSBzero v (hA'A hvA')
      have hcast_eq : (∑ u ∈ S_B, w u v : ZMod q) = ((S_B.filter (H.Adj v)).card : ZMod q) := by
        have hsymm : ∀ u : V, w u v = if H.Adj v u then (1 : ZMod q) else 0 := by
          intro u; dsimp only [w]; simp only [H.adj_comm]
        simp_rw [hsymm]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcast_eq] at hzero_v
      have hdvd : q ∣ (S_B.filter (H.Adj v)).card := (ZMod.natCast_eq_zero_iff _ _).mp hzero_v
      exact ⟨Nat.le_of_dvd hpos_v hdvd, hdvd⟩
    · -- Case v ∈ S_B ⊆ B(A) ⊆ R: all neighbors of v in F equal all neighbors of v in A!
      have hdeg_eq : F.filter (H.Adj v) = A.filter (H.Adj v) := by
        ext u
        simp only [F, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨huA' | huSB, hadj⟩
          · exact ⟨hA'A huA', hadj⟩
          · exact absurd hadj (hBipR v (hSBR hvSB) u (hSBR huSB))
        · rintro ⟨huA, hadj⟩
          refine ⟨Or.inl ?_, hadj⟩
          rw [Finset.mem_filter]
          refine ⟨huA, Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvSB, hadj.symm⟩⟩⟩
      unfold inducedDeg
      rw [hdeg_eq]
      have hvB := Finset.mem_filter.mp (hSBsub hvSB)
      exact ⟨hvB.2.2, Nat.dvd_of_mod_eq_zero hvB.2.1⟩
  · -- Cardinality bound: |F| = |A'| + |S_B| ≥ q + |R| * margin
    obtain ⟨u₀, hu₀⟩ := hSBne
    have hsubA' : A.filter (H.Adj u₀) ⊆ A' := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hv.2.symm⟩⟩⟩
    have hqA' : q ≤ A'.card := by
      have hu₀B := Finset.mem_filter.mp (hSBsub hu₀)
      exact le_trans hu₀B.2.2 (Finset.card_le_card hsubA')
    have hFcard : F.card = A'.card + S_B.card := Finset.card_union_of_disjoint hDisjA'SB
    have hFreal : (F.card : ℝ) = (A'.card : ℝ) + (S_B.card : ℝ) := by exact_mod_cast hFcard
    have hqA'_real : (q : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast hqA'
    linarith

/--
**Theorem 1(a) (Existence at `δ ≥ 2 q² C`).**
Every finite simple bipartite graph `H` on `(L, R)` (`|L| ≤ |R|`, `R` nonempty) with every
vertex in `R` having degree at least `δ ≥ 2 q² C` contains a nonempty induced subgraph `F`
whose vertices all have positive degree divisible by `q` (hence `≥ q`).
-/
theorem bipartite_induced_afk_exists {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Finset V) (q δ : ℕ) (C : ℝ)
    (hq : 2 ≤ q) (hC : 1 ≤ C)
    (hDisj : Disjoint L R)
    (hBipL : ∀ u ∈ L, ∀ v ∈ L, ¬ H.Adj u v)
    (hBipR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v)
    (hCard : L.card ≤ R.card)
    (hRne : R.Nonempty)
    (hDeg : ∀ u ∈ R, δ ≤ (L.filter (H.Adj u)).card)
    (hδ : 2 * (q : ℝ) ^ 2 * C ≤ (δ : ℝ))
    (hDav : ∀ (A : Finset V) (T : Finset V), C * (A.card : ℝ) < (T.card : ℝ) →
      ∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ A, ∑ u ∈ U, (if H.Adj u v then (1 : ZMod q) else 0) = 0) :
    ∃ F ⊆ L ∪ R, F.Nonempty ∧
      ∀ v ∈ F, q ≤ inducedDeg H F v ∧ q ∣ inducedDeg H F v := by
  have hC0 : 0 < C := by linarith
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hδ1_gt : 2 * (q : ℝ) ^ 2 * C < ((δ + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hden_pos : 0 < ((δ + 1 : ℕ) : ℝ) * C := by positivity
  let pmax : ℝ := Real.sqrt (2 / (((δ + 1 : ℕ) : ℝ) * C))
  have hp0 : 0 < pmax := Real.sqrt_pos.mpr (by positivity)
  have hp1 : pmax ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one hden_pos]
    nlinarith
  have hp_sq : pmax ^ 2 = 2 / (((δ + 1 : ℕ) : ℝ) * C) :=
    Real.sq_sqrt (by positivity)
  have hmargin : 0 < 1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2 := by
    -- Show 1 / ((δ + 1) * pmax) + C * pmax / 2 = C * pmax < 1 / q
    have hmatch : 1 / (((δ + 1 : ℕ) : ℝ) * pmax) = C * pmax / 2 := by
      have hp_ne : pmax ≠ 0 := ne_of_gt hp0
      have hδ1_ne : ((δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hC_ne : C ≠ 0 := ne_of_gt hC0
      field_simp [hp_ne, hδ1_ne]
      have hmul : C * pmax ^ 2 * ((δ + 1 : ℕ) : ℝ) = 2 := by
        rw [hp_sq]
        field_simp [hδ1_ne, hC_ne]
      linarith
    have hlt : C * pmax < 1 / (q : ℝ) := by
      have hsq : (C * pmax) ^ 2 < (1 / (q : ℝ)) ^ 2 := by
        calc
          (C * pmax) ^ 2 = C ^ 2 * pmax ^ 2 := by ring
          _ = C ^ 2 * (2 / (((δ + 1 : ℕ) : ℝ) * C)) := by rw [hp_sq]
          _ = 2 * C / ((δ + 1 : ℕ) : ℝ) := by
              have hC_ne : C ≠ 0 := ne_of_gt hC0
              have hδ1_ne : ((δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hC_ne, hδ1_ne]
          _ < 1 / (q : ℝ) ^ 2 := by
              rw [div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ = (1 / (q : ℝ)) ^ 2 := by ring
      nlinarith [sq_nonneg (C * pmax - 1 / (q : ℝ)), mul_pos hC0 hp0,
        (by positivity : (0 : ℝ) < 1 / (q : ℝ))]
    linarith
  obtain ⟨F, hFsub, hFne, hFdeg, _⟩ :=
    bipartite_induced_afk_margin H L R q δ C pmax hq (by linarith) hp0 hp1
      hDisj hBipL hBipR hCard hRne hDeg hDav hmargin
  exact ⟨F, hFsub, hFne, hFdeg⟩

/--
**Theorem 1(b) (Explicit Linear Size at `δ ≥ 4 q² C`).**
Under the same hypotheses with `δ ≥ 4 q² C`, the induced `0 (mod q)` subgraph `F` satisfies
`((1 - 1 / Real.sqrt 2) / (2 * q)) * (L.card + R.card) + q ≤ F.card`.
-/
theorem bipartite_induced_afk_linear {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Finset V) (q δ : ℕ) (C : ℝ)
    (hq : 2 ≤ q) (hC : 1 ≤ C)
    (hDisj : Disjoint L R)
    (hBipL : ∀ u ∈ L, ∀ v ∈ L, ¬ H.Adj u v)
    (hBipR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v)
    (hCard : L.card ≤ R.card)
    (hRne : R.Nonempty)
    (hDeg : ∀ u ∈ R, δ ≤ (L.filter (H.Adj u)).card)
    (hδ : 4 * (q : ℝ) ^ 2 * C ≤ (δ : ℝ))
    (hDav : ∀ (A : Finset V) (T : Finset V), C * (A.card : ℝ) < (T.card : ℝ) →
      ∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ A, ∑ u ∈ U, (if H.Adj u v then (1 : ZMod q) else 0) = 0) :
    ∃ F ⊆ L ∪ R, F.Nonempty ∧
      (∀ v ∈ F, q ≤ inducedDeg H F v ∧ q ∣ inducedDeg H F v) ∧
      ((1 - 1 / Real.sqrt 2) / (2 * (q : ℝ))) * ((L.card + R.card : ℕ) : ℝ) + (q : ℝ)
        ≤ (F.card : ℝ) := by
  have hC0 : 0 < C := by linarith
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let pmax : ℝ := 1 / (Real.sqrt 2 * (q : ℝ) * C)
  have hp0 : 0 < pmax := by positivity
  have hp1 : pmax ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h2q : (2 : ℝ) ≤ Real.sqrt 2 * (q : ℝ) := by nlinarith
    nlinarith
  have hterm1 : C * pmax / 2 = 1 / (2 * Real.sqrt 2 * (q : ℝ)) := by
    dsimp only [pmax]
    have hC_ne : C ≠ 0 := ne_of_gt hC0
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
    field_simp [hC_ne, hq_ne, hs2_ne]
  have hterm2 : 1 / (((δ + 1 : ℕ) : ℝ) * pmax) ≤ 1 / (2 * Real.sqrt 2 * (q : ℝ)) := by
    have hδ1 : 4 * (q : ℝ) ^ 2 * C ≤ ((δ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hC_ne : C ≠ 0 := ne_of_gt hC0
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
    have hprod : 2 * Real.sqrt 2 * (q : ℝ) ≤ ((δ + 1 : ℕ) : ℝ) * pmax := by
      dsimp only [pmax]
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      calc
        2 * Real.sqrt 2 * (q : ℝ) * (Real.sqrt 2 * (q : ℝ) * C)
          = 2 * (Real.sqrt 2 ^ 2) * (q : ℝ) ^ 2 * C := by ring
        _ = 4 * (q : ℝ) ^ 2 * C := by rw [hs2_sq]; ring
        _ ≤ ((δ + 1 : ℕ) : ℝ) := hδ1
    exact one_div_le_one_div_of_le (by positivity) hprod
  have hmargin_ge :
      (1 - 1 / Real.sqrt 2) / (q : ℝ) ≤
        1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2 := by
    have hsum_eq : (1 - 1 / Real.sqrt 2) / (q : ℝ) =
        1 / (q : ℝ) - 1 / (2 * Real.sqrt 2 * (q : ℝ)) - 1 / (2 * Real.sqrt 2 * (q : ℝ)) := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
      field_simp [hq_ne, hs2_ne]
      ring
    linarith
  have hmargin_pos : 0 < 1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2 := by
    have h1 : 0 < 1 - 1 / Real.sqrt 2 := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2_pos).mpr hs2_gt1
      linarith
    have h2 : 0 < (1 - 1 / Real.sqrt 2) / (q : ℝ) := div_pos h1 hq_pos
    linarith
  obtain ⟨F, hFsub, hFne, hFdeg, hFsize⟩ :=
    bipartite_induced_afk_margin H L R q δ C pmax hq (by linarith) hp0 hp1
      hDisj hBipL hBipR hCard hRne hDeg hDav hmargin_pos
  refine ⟨F, hFsub, hFne, hFdeg, ?_⟩
  have hLR : ((L.card + R.card : ℕ) : ℝ) ≤ 2 * (R.card : ℝ) := by
    have : L.card + R.card ≤ 2 * R.card := by omega
    exact_mod_cast this
  have hc_nonneg : 0 ≤ (1 - 1 / Real.sqrt 2) / (2 * (q : ℝ)) := by
    have : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2_pos).mpr hs2_gt1
    positivity
  have hstep1 :
      ((1 - 1 / Real.sqrt 2) / (2 * (q : ℝ))) * ((L.card + R.card : ℕ) : ℝ) ≤
        (R.card : ℝ) * ((1 - 1 / Real.sqrt 2) / (q : ℝ)) := by
    calc
      ((1 - 1 / Real.sqrt 2) / (2 * (q : ℝ))) * ((L.card + R.card : ℕ) : ℝ)
        ≤ ((1 - 1 / Real.sqrt 2) / (2 * (q : ℝ))) * (2 * (R.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hLR hc_nonneg
      _ = (R.card : ℝ) * ((1 - 1 / Real.sqrt 2) / (q : ℝ)) := by ring
  have hstep2 :
      (R.card : ℝ) * ((1 - 1 / Real.sqrt 2) / (q : ℝ)) ≤
        (R.card : ℝ) * (1 / (q : ℝ) - 1 / (((δ + 1 : ℕ) : ℝ) * pmax) - C * pmax / 2) :=
    mul_le_mul_of_nonneg_left hmargin_ge (by positivity)
  linarith

/--
**Main Theorem 1 (`bipartite_induced_afk`) — Stated Directly via Mathlib's `SimpleGraph.induce`.**
Combines existence at `δ ≥ 2 q² C` and explicit linear order at `δ ≥ 4 q² C`, expressing all
degrees directly through Mathlib's `(H.induce (F : Set V)).degree`.
-/
theorem bipartite_induced_afk {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Finset V) (q δ : ℕ) (C : ℝ)
    (hq : 2 ≤ q) (hC : 1 ≤ C)
    (hDisj : Disjoint L R)
    (hBipL : ∀ u ∈ L, ∀ v ∈ L, ¬ H.Adj u v)
    (hBipR : ∀ u ∈ R, ∀ v ∈ R, ¬ H.Adj u v)
    (hCard : L.card ≤ R.card)
    (hRne : R.Nonempty)
    (hDeg : ∀ u ∈ R, δ ≤ (L.filter (H.Adj u)).card)
    (hDav : ∀ (A : Finset V) (T : Finset V), C * (A.card : ℝ) < (T.card : ℝ) →
      ∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ A, ∑ u ∈ U, (if H.Adj u v then (1 : ZMod q) else 0) = 0) :
    (2 * (q : ℝ) ^ 2 * C ≤ (δ : ℝ) →
      ∃ F ⊆ L ∪ R, F.Nonempty ∧
        ∀ (v : V) (hv : v ∈ F),
          q ≤ (H.induce (F : Set V)).degree ⟨v, hv⟩ ∧
          q ∣ (H.induce (F : Set V)).degree ⟨v, hv⟩) ∧
    (4 * (q : ℝ) ^ 2 * C ≤ (δ : ℝ) →
      ∃ F ⊆ L ∪ R, F.Nonempty ∧
        (∀ (v : V) (hv : v ∈ F),
          q ≤ (H.induce (F : Set V)).degree ⟨v, hv⟩ ∧
          q ∣ (H.induce (F : Set V)).degree ⟨v, hv⟩) ∧
        ((1 - 1 / Real.sqrt 2) / (2 * (q : ℝ))) * ((L.card + R.card : ℕ) : ℝ) + (q : ℝ)
          ≤ (F.card : ℝ)) := by
  constructor
  · intro hδ
    obtain ⟨F, hFsub, hFne, hFdeg⟩ :=
      bipartite_induced_afk_exists H L R q δ C hq hC hDisj hBipL hBipR hCard hRne hDeg hδ hDav
    refine ⟨F, hFsub, hFne, fun v hv => ?_⟩
    rw [inducedDeg_eq_induce_degree H F hv]
    exact hFdeg v hv
  · intro hδ
    obtain ⟨F, hFsub, hFne, hFdeg, hFcard⟩ :=
      bipartite_induced_afk_linear H L R q δ C hq hC hDisj hBipL hBipR hCard hRne hDeg hδ hDav
    refine ⟨F, hFsub, hFne, (fun v hv => ?_), hFcard⟩
    rw [inducedDeg_eq_induce_degree H F hv]
    exact hFdeg v hv

end InducedAFK
