import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Deterministic Lower Bound `D_bip(3) ≥ 5` via the Bipartite Complement of the Heawood Graph

This file constructs the 14-vertex 4-regular simple bipartite graph `heawoodCompGraph` on
`Fin 7 ⊕ Fin 7` (the bipartite complement of the Heawood / Fano plane `PG(2, 2)` Levi graph,
with `(Sum.inl i) ~ (Sum.inr j) ↔ (j - i) ∈ {0, 1, 2, 4}`) and formally proves:

1. `heawoodCompGraph_bipartite`: `leftPart` and `rightPart` partition `Fin 7 ⊕ Fin 7` into two
   disjoint independent sets of size 7.
2. `heawoodCompGraph_four_regular`: every vertex has degree `4`.
3. `heawoodCompGraph_no_mod3_induced`: `heawoodCompGraph` contains **no** nonempty induced
   subgraph whose vertices all have positive degree divisible by `3`.

The proof formalizes the elementary 5-line Fano-plane incidence argument (`k ∈ {3, 4, 5, 6, 7}`)
with 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `decide`, and 0 custom axioms.
-/

open Finset

namespace HeawoodMod3

/-- Difference set `{3, 5, 6}` of the Fano plane `PG(2, 2)` in `Fin 7`. -/
def fanoDiffSet : Finset (Fin 7) := {3, 5, 6}

/-- Complement difference set `{0, 1, 2, 4}` in `Fin 7`. -/
def heawoodCompDiffSet : Finset (Fin 7) := {0, 1, 2, 4}

/-- Point-line incidence relation of the Fano plane `PG(2, 2)`: point `i` lies on line `j`. -/
def fanoInc (i j : Fin 7) : Prop := j - i ∈ fanoDiffSet

instance : DecidableRel fanoInc := fun i j => by
  unfold fanoInc
  infer_instance

/-- The set of points incident to line `j` in `PG(2, 2)`. -/
def fanoLine (j : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => fanoInc i j)

/-- The set of lines incident to point `i` in `PG(2, 2)`. -/
def fanoPencil (i : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => fanoInc i j)

/-- Left bipartition class `Sum.inl '' univ`. -/
def leftPart : Finset (Fin 7 ⊕ Fin 7) := Finset.univ.image Sum.inl

/-- Right bipartition class `Sum.inr '' univ`. -/
def rightPart : Finset (Fin 7 ⊕ Fin 7) := Finset.univ.image Sum.inr

/-- The 14-vertex 4-regular bipartite complement of the Heawood graph (`PG(2, 2)` Levi graph). -/
def heawoodCompGraph : SimpleGraph (Fin 7 ⊕ Fin 7) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr j => j - i ∈ heawoodCompDiffSet
    | Sum.inr j, Sum.inl i => j - i ∈ heawoodCompDiffSet
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance : DecidableRel heawoodCompGraph.Adj := fun x y => by
  cases x <;> cases y <;> dsimp [heawoodCompGraph] <;> infer_instance

lemma mem_fanoDiffSet_iff_not_mem_comp (x : Fin 7) :
    x ∈ fanoDiffSet ↔ x ∉ heawoodCompDiffSet := by
  fin_cases x <;> simp [fanoDiffSet, heawoodCompDiffSet]

lemma heawoodCompGraph_adj_inl_inr (i j : Fin 7) :
    heawoodCompGraph.Adj (Sum.inl i) (Sum.inr j) ↔ ¬ fanoInc i j := by
  change (j - i ∈ heawoodCompDiffSet) ↔ ¬ (j - i ∈ fanoDiffSet)
  rw [mem_fanoDiffSet_iff_not_mem_comp, not_not]

lemma heawoodCompGraph_adj_inr_inl (j i : Fin 7) :
    heawoodCompGraph.Adj (Sum.inr j) (Sum.inl i) ↔ ¬ fanoInc i j := by
  rw [heawoodCompGraph.adj_comm]
  exact heawoodCompGraph_adj_inl_inr i j

lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma fin7_sub_eq_iff (j i c : Fin 7) : j - i = c ↔ i = j - c := by
  have hj := j.isLt
  have hi := i.isLt
  have hc := c.isLt
  simp only [Fin.ext_iff, Fin.val_sub]
  omega

lemma fin7_sub_eq_iff_add (j i c : Fin 7) : j - i = c ↔ j = i + c := by
  have hj := j.isLt
  have hi := i.isLt
  have hc := c.isLt
  simp only [Fin.ext_iff, Fin.val_sub, Fin.val_add]
  omega

lemma fanoLine_eq (j : Fin 7) : fanoLine j = {j + 4, j + 2, j + 1} := by
  ext i
  simp only [fanoLine, fanoInc, fanoDiffSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, fin7_sub_eq_iff]
  have h3 : j - 3 = j + 4 := by fin_cases j <;> rfl
  have h5 : j - 5 = j + 2 := by fin_cases j <;> rfl
  have h6 : j - 6 = j + 1 := by fin_cases j <;> rfl
  rw [h3, h5, h6]

lemma fanoPencil_eq (i : Fin 7) : fanoPencil i = {i + 3, i + 5, i + 6} := by
  ext j
  simp only [fanoPencil, fanoInc, fanoDiffSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, fin7_sub_eq_iff_add]

lemma fanoLine_card (j : Fin 7) : (fanoLine j).card = 3 := by
  rw [fanoLine_eq]
  fin_cases j <;> simp

lemma fanoPencil_card (i : Fin 7) : (fanoPencil i).card = 3 := by
  rw [fanoPencil_eq]
  fin_cases i <;> simp

lemma fanoLine_inter_card {j₁ j₂ : Fin 7} (hne : j₁ ≠ j₂) :
    (fanoLine j₁ ∩ fanoLine j₂).card = 1 := by
  rw [fanoLine_eq, fanoLine_eq]
  fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Bipartition structure of `heawoodCompGraph`. -/
theorem heawoodCompGraph_bipartite :
    Disjoint leftPart rightPart ∧
    leftPart ∪ rightPart = Finset.univ ∧
    (∀ u ∈ leftPart, ∀ v ∈ leftPart, ¬ heawoodCompGraph.Adj u v) ∧
    (∀ u ∈ rightPart, ∀ v ∈ rightPart, ¬ heawoodCompGraph.Adj u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨b, _, hb⟩
    cases hb
  · ext x
    simp only [Finset.mem_union, leftPart, rightPart, Finset.mem_image]
    constructor
    · intro _; exact Finset.mem_univ x
    · intro _
      cases x with
      | inl i => exact Or.inl ⟨i, Finset.mem_univ i, rfl⟩
      | inr j => exact Or.inr ⟨j, Finset.mem_univ j, rfl⟩
  · intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
    exact hadj
  · intro u hu v hv hadj
    rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
    exact hadj

/-- Every vertex of `heawoodCompGraph` has degree `4`. -/
theorem heawoodCompGraph_four_regular (v : Fin 7 ⊕ Fin 7) :
    heawoodCompGraph.degree v = 4 := by
  rw [SimpleGraph.degree]
  cases v with
  | inl i =>
    have hcard : (heawoodCompGraph.neighborFinset (Sum.inl i)).card =
        (Finset.univ.filter (fun j : Fin 7 => ¬ fanoInc i j)).card := by
      apply Finset.card_bij (fun x _ => match x with | Sum.inl _ => 0 | Sum.inr j => j)
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        cases x with
        | inl _ => exact False.elim hx
        | inr j =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (heawoodCompGraph_adj_inl_inr i j).mp hx⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
        cases x₁ with
        | inl _ => exact False.elim hx₁
        | inr j₁ =>
          cases x₂ with
          | inl _ => exact False.elim hx₂
          | inr j₂ => exact congrArg Sum.inr h
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset ..).mpr ((heawoodCompGraph_adj_inl_inr i j).mpr hj.2), rfl⟩
    rw [hcard]
    have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin 7)) (fun j => fanoInc i j)
    have hp := fanoPencil_card i
    unfold fanoPencil at hp
    have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  | inr j =>
    have hcard : (heawoodCompGraph.neighborFinset (Sum.inr j)).card =
        (Finset.univ.filter (fun i : Fin 7 => ¬ fanoInc i j)).card := by
      apply Finset.card_bij (fun x _ => match x with | Sum.inl i => i | Sum.inr _ => 0)
      · intro x hx
        rw [SimpleGraph.mem_neighborFinset] at hx
        cases x with
        | inr _ => exact False.elim hx
        | inl i =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (heawoodCompGraph_adj_inr_inl j i).mp hx⟩
      · intro x₁ hx₁ x₂ hx₂ h
        rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
        cases x₁ with
        | inr _ => exact False.elim hx₁
        | inl i₁ =>
          cases x₂ with
          | inr _ => exact False.elim hx₂
          | inl i₂ => exact congrArg Sum.inl h
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact ⟨Sum.inl i, (SimpleGraph.mem_neighborFinset ..).mpr ((heawoodCompGraph_adj_inr_inl j i).mpr hi.2), rfl⟩
    rw [hcard]
    have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin 7)) (fun i => fanoInc i j)
    have hl := fanoLine_card j
    unfold fanoLine at hl
    have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega

lemma induce_degree_inl (F : Finset (Fin 7 ⊕ Fin 7)) {i : Fin 7} (hi : Sum.inl i ∈ F) :
    (heawoodCompGraph.induce (F : Set (Fin 7 ⊕ Fin 7))).degree ⟨Sum.inl i, hi⟩ =
      ((Finset.univ.filter (fun j : Fin 7 => Sum.inr j ∈ F)).filter (fun j => ¬ fanoInc i j)).card := by
  classical
  rw [SimpleGraph.degree]
  apply Finset.card_bij (fun (w : ↑(F : Set (Fin 7 ⊕ Fin 7))) _ =>
    match w.1 with | Sum.inl _ => 0 | Sum.inr j => j)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases w with ⟨x, hxF⟩
    cases x with
    | inl _ => exact False.elim hw
    | inr j =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxF, (heawoodCompGraph_adj_inl_inr i j).mp hw⟩
  · intro w₁ hw₁ w₂ hw₂ h
    rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases w₁ with ⟨x₁, hx₁⟩
    rcases w₂ with ⟨x₂, hx₂⟩
    cases x₁ with
    | inl _ => exact False.elim hw₁
    | inr j₁ =>
      cases x₂ with
      | inl _ => exact False.elim hw₂
      | inr j₂ =>
        dsimp only at h
        exact Subtype.ext (congrArg Sum.inr h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨Sum.inr j, hj.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (heawoodCompGraph_adj_inl_inr i j).mpr hj.2

lemma induce_degree_inr (F : Finset (Fin 7 ⊕ Fin 7)) {j : Fin 7} (hj : Sum.inr j ∈ F) :
    (heawoodCompGraph.induce (F : Set (Fin 7 ⊕ Fin 7))).degree ⟨Sum.inr j, hj⟩ =
      ((Finset.univ.filter (fun i : Fin 7 => Sum.inl i ∈ F)).filter (fun i => ¬ fanoInc i j)).card := by
  classical
  rw [SimpleGraph.degree]
  apply Finset.card_bij (fun (w : ↑(F : Set (Fin 7 ⊕ Fin 7))) _ =>
    match w.1 with | Sum.inl i => i | Sum.inr _ => 0)
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases w with ⟨x, hxF⟩
    cases x with
    | inr _ => exact False.elim hw
    | inl i =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxF, (heawoodCompGraph_adj_inr_inl j i).mp hw⟩
  · intro w₁ hw₁ w₂ hw₂ h
    rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases w₁ with ⟨x₁, hx₁⟩
    rcases w₂ with ⟨x₂, hx₂⟩
    cases x₁ with
    | inr _ => exact False.elim hw₁
    | inl i₁ =>
      cases x₂ with
      | inr _ => exact False.elim hw₂
      | inl i₂ =>
        dsimp only at h
        exact Subtype.ext (congrArg Sum.inl h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨Sum.inl i, hi.1⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (heawoodCompGraph_adj_inr_inl j i).mpr hi.2

/--
**Main Theorem (`heawoodCompGraph_no_mod3_induced`).**
The 14-vertex 4-regular bipartite graph `heawoodCompGraph` contains no nonempty induced
subgraph in which every vertex has positive degree divisible by `3`. Consequently,
`D_bip(3) ≥ 5` and `M(3) ≥ 5`.
-/
theorem heawoodCompGraph_no_mod3_induced :
    ¬ ∃ F : Finset (Fin 7 ⊕ Fin 7), F.Nonempty ∧
      ∀ (v : Fin 7 ⊕ Fin 7) (hv : v ∈ F),
        3 ≤ (heawoodCompGraph.induce (F : Set (Fin 7 ⊕ Fin 7))).degree ⟨v, hv⟩ ∧
        3 ∣ (heawoodCompGraph.induce (F : Set (Fin 7 ⊕ Fin 7))).degree ⟨v, hv⟩ := by
  rintro ⟨F, hFne, hFdeg⟩
  let A : Finset (Fin 7) := Finset.univ.filter (fun i => Sum.inl i ∈ F)
  let B : Finset (Fin 7) := Finset.univ.filter (fun j => Sum.inr j ∈ F)
  -- Step 1: Every vertex in A (resp. B) has induced degree exactly 3 (since Δ = 4)
  have hdegA : ∀ i ∈ A, (B.filter (fun j => ¬ fanoInc i j)).card = 3 := by
    intro i hi
    have hiF : Sum.inl i ∈ F := (Finset.mem_filter.mp hi).2
    have h3 := hFdeg (Sum.inl i) hiF
    rw [induce_degree_inl F hiF] at h3
    change 3 ≤ (B.filter (fun j => ¬ fanoInc i j)).card ∧
      3 ∣ (B.filter (fun j => ¬ fanoInc i j)).card at h3
    have hle4 : (B.filter (fun j => ¬ fanoInc i j)).card ≤ 4 := by
      have hsub : B.filter (fun j => ¬ fanoInc i j) ⊆ Finset.univ.filter (fun j => ¬ fanoInc i j) :=
        Finset.filter_subset_filter _ (Finset.subset_univ B)
      have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin 7)) (fun j => fanoInc i j)
      have hp := fanoPencil_card i
      unfold fanoPencil at hp
      have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
      have hcard_le := Finset.card_le_card hsub
      omega
    obtain ⟨m, hm⟩ := h3.2
    have h3ge : 3 ≤ (B.filter (fun j => ¬ fanoInc i j)).card := h3.1
    omega
  have hdegB : ∀ j ∈ B, (A.filter (fun i => ¬ fanoInc i j)).card = 3 := by
    intro j hj
    have hjF : Sum.inr j ∈ F := (Finset.mem_filter.mp hj).2
    have h3 := hFdeg (Sum.inr j) hjF
    rw [induce_degree_inr F hjF] at h3
    change 3 ≤ (A.filter (fun i => ¬ fanoInc i j)).card ∧
      3 ∣ (A.filter (fun i => ¬ fanoInc i j)).card at h3
    have hle4 : (A.filter (fun i => ¬ fanoInc i j)).card ≤ 4 := by
      have hsub : A.filter (fun i => ¬ fanoInc i j) ⊆ Finset.univ.filter (fun i => ¬ fanoInc i j) :=
        Finset.filter_subset_filter _ (Finset.subset_univ A)
      have hpart := card_filter_add_card_filter_not (Finset.univ : Finset (Fin 7)) (fun i => fanoInc i j)
      have hl := fanoLine_card j
      unfold fanoLine at hl
      have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
      have hcard_le := Finset.card_le_card hsub
      omega
    obtain ⟨m, hm⟩ := h3.2
    have h3ge : 3 ≤ (A.filter (fun i => ¬ fanoInc i j)).card := h3.1
    omega
  -- Step 2: Double-counting edges gives |A| = |B| = k ∈ {3, 4, 5, 6, 7}
  have hAB : A.card = B.card := by
    have hsum1 : ∑ i ∈ A, (B.filter (fun j => ¬ fanoInc i j)).card = 3 * A.card := by
      rw [Finset.sum_congr rfl hdegA, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ j ∈ B, (A.filter (fun i => ¬ fanoInc i j)).card = 3 * B.card := by
      rw [Finset.sum_congr rfl hdegB, Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ i ∈ A, (B.filter (fun j => ¬ fanoInc i j)).card =
        ∑ j ∈ B, (A.filter (fun i => ¬ fanoInc i j)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hApos : 0 < A.card := by
    obtain ⟨v, hvF⟩ := hFne
    cases v with
    | inl i => exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvF⟩⟩
    | inr j =>
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvF⟩⟩
      omega
  have hA_ge3 : 3 ≤ A.card := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hApos
    have h3 := hdegA i₀ hi₀
    have hle : (B.filter (fun j => ¬ fanoInc i₀ j)).card ≤ B.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hA_le7 : A.card ≤ 7 := by
    calc A.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = 7 := by simp
  -- Step 3: Complement incidence degrees in the Fano plane
  let Ac : Finset (Fin 7) := Finset.univ \ A
  let Bc : Finset (Fin 7) := Finset.univ \ B
  have hAc_card : Ac.card = 7 - A.card := by
    have h : Ac.card + A.card = (Finset.univ : Finset (Fin 7)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  have hBc_card : Bc.card = 7 - B.card := by
    have h : Bc.card + B.card = (Finset.univ : Finset (Fin 7)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have hu : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
    omega
  have hincA_Bc : ∀ i ∈ A, (fanoPencil i ∩ Bc).card = 6 - A.card := by
    intro i hi
    have hpartB := card_filter_add_card_filter_not B (fun j => fanoInc i j)
    have hdeg3 := hdegA i hi
    have hpenB : (fanoPencil i ∩ B).card = B.card - 3 := by
      have heq : fanoPencil i ∩ B = B.filter (fun j => fanoInc i j) := by
        ext j; simp only [fanoPencil, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [heq]; omega
    have hdisj : Disjoint (fanoPencil i ∩ B) (fanoPencil i ∩ Bc) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion : (fanoPencil i ∩ B) ∪ (fanoPencil i ∩ Bc) = fanoPencil i := by
      ext j
      simp only [Bc, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hsum : (fanoPencil i ∩ B).card + (fanoPencil i ∩ Bc).card = (fanoPencil i).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hp3 := fanoPencil_card i
    omega
  have hincB_Ac : ∀ j ∈ B, (fanoLine j ∩ Ac).card = 6 - A.card := by
    intro j hj
    have hpartA := card_filter_add_card_filter_not A (fun i => fanoInc i j)
    have hdeg3 := hdegB j hj
    have hlineA : (fanoLine j ∩ A).card = A.card - 3 := by
      have heq : fanoLine j ∩ A = A.filter (fun i => fanoInc i j) := by
        ext i; simp only [fanoLine, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [heq]; omega
    have hdisj : Disjoint (fanoLine j ∩ A) (fanoLine j ∩ Ac) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion : (fanoLine j ∩ A) ∪ (fanoLine j ∩ Ac) = fanoLine j := by
      ext i
      simp only [Ac, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hsum : (fanoLine j ∩ A).card + (fanoLine j ∩ Ac).card = (fanoLine j).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hl3 := fanoLine_card j
    omega
  -- Step 4: Rule out k = 7 immediately (since k - 3 = 4 > 3 = |fanoPencil i|)
  have hA_le6 : A.card ≤ 6 := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hApos
    have hpartB := card_filter_add_card_filter_not B (fun j => fanoInc i₀ j)
    have hdeg3 := hdegA i₀ hi₀
    have hsub : B.filter (fun j => fanoInc i₀ j) ⊆ fanoPencil i₀ := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    have hle := Finset.card_le_card hsub
    have hp3 := fanoPencil_card i₀
    omega
  -- Step 5: Dispatch the four remaining cases k ∈ {3, 4, 5, 6} via Fano incidence
  have hcases : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
  rcases hcases with hk3 | hk4 | hk5 | hk6
  · -- Case k = 3: |Ac| = 4 and every line j ∈ B lies inside Ac, but 2 lines cover 5 points
    have hB_ge2 : 1 < B.card := by omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hB_ge2
    have hsub1 : fanoLine j₁ ⊆ Ac := by
      have hc := hincB_Ac j₁ hj₁
      have hl3 := fanoLine_card j₁
      have heq : fanoLine j₁ ∩ Ac = fanoLine j₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have hsub2 : fanoLine j₂ ⊆ Ac := by
      have hc := hincB_Ac j₂ hj₂
      have hl3 := fanoLine_card j₂
      have heq : fanoLine j₂ ∩ Ac = fanoLine j₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      rw [← heq]
      exact Finset.inter_subset_right
    have hunion_sub : fanoLine j₁ ∪ fanoLine j₂ ⊆ Ac := Finset.union_subset hsub1 hsub2
    have hcard_union := Finset.card_union_add_card_inter (fanoLine j₁) (fanoLine j₂)
    have hl1 := fanoLine_card j₁
    have hl2 := fanoLine_card j₂
    have hint := fanoLine_inter_card hne
    have hle := Finset.card_le_card hunion_sub
    omega
  · -- Case k = 4: |Ac| = 3 and each j ∈ B determines a distinct 2-subset of Ac, so |B| ≤ C(3,2) = 3
    let f : Fin 7 → Finset (Fin 7) := fun j => fanoLine j ∩ Ac
    have hmaps : ∀ j ∈ B, f j ∈ Ac.powersetCard 2 := by
      intro j hj
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, ?_⟩
      have hc := hincB_Ac j hj
      dsimp only [f]
      omega
    have hinj : Set.InjOn f (B : Set (Fin 7)) := by
      intro j₁ hj₁ j₂ hj₂ hfeq
      by_contra hne
      have hsub : f j₁ ⊆ fanoLine j₁ ∩ fanoLine j₂ := by
        intro i hi
        have hi1 : i ∈ fanoLine j₁ := (Finset.mem_inter.mp hi).1
        have hi2 : i ∈ fanoLine j₂ := by
          rw [hfeq] at hi
          exact (Finset.mem_inter.mp hi).1
        exact Finset.mem_inter.mpr ⟨hi1, hi2⟩
      have hle := Finset.card_le_card hsub
      have hint := fanoLine_inter_card hne
      have hc := hincB_Ac j₁ hj₁
      dsimp only [f] at hle
      omega
    have hcard_img : (B.image f).card = B.card := Finset.card_image_of_injOn hinj
    have hsub_img : B.image f ⊆ Ac.powersetCard 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨j, hj, rfl⟩
      exact hmaps j hj
    have hle := Finset.card_le_card hsub_img
    rw [hcard_img, Finset.card_powersetCard, hAc_card, hk4] at hle
    have hchoose : Nat.choose (7 - 4) 2 = 3 := by norm_num
    omega
  · -- Case k = 5: |Bc| = 2, say {j₁, j₂}; every i ∈ A lies in (L₁ \ L₂) ∪ (L₂ \ L₁) of size 4 < 5
    have hBc2 : Bc.card = 2 := by omega
    obtain ⟨j₁, j₂, hne, hBceq⟩ := Finset.card_eq_two.mp hBc2
    have hA_sub : A ⊆ (fanoLine j₁ \ fanoLine j₂) ∪ (fanoLine j₂ \ fanoLine j₁) := by
      intro i hi
      have hc := hincA_Bc i hi
      rw [hk5, hBceq] at hc
      have hc1 : (fanoPencil i ∩ {j₁, j₂}).card = 1 := by omega
      have hmem : j₁ ∈ fanoPencil i ∨ j₂ ∈ fanoPencil i := by
        by_contra hnone
        push Not at hnone
        have hemp : fanoPencil i ∩ {j₁, j₂} = ∅ := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro hj (rfl | rfl)
          · exact hnone.1 hj
          · exact hnone.2 hj
        rw [hemp, Finset.card_empty] at hc1
        omega
      have hnotboth : ¬ (j₁ ∈ fanoPencil i ∧ j₂ ∈ fanoPencil i) := by
        rintro ⟨h1, h2⟩
        have hpair : fanoPencil i ∩ {j₁, j₂} = {j₁, j₂} := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            and_iff_right_iff_imp]
          rintro (rfl | rfl) <;> assumption
        rw [hpair, Finset.card_pair hne] at hc1
        omega
      rcases hmem with h1 | h2
      · have hnot2 : j₂ ∉ fanoPencil i := fun h => hnotboth ⟨h1, h⟩
        apply Finset.mem_union_left
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h1).2⟩,
          fun h => hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, (Finset.mem_filter.mp h).2⟩)⟩
      · have hnot1 : j₁ ∉ fanoPencil i := fun h => hnotboth ⟨h, h2⟩
        apply Finset.mem_union_right
        rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h2).2⟩,
          fun h => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, (Finset.mem_filter.mp h).2⟩)⟩
    have hleA := Finset.card_le_card hA_sub
    have hcard_u : ((fanoLine j₁ \ fanoLine j₂) ∪ (fanoLine j₂ \ fanoLine j₁)).card ≤
        (fanoLine j₁ \ fanoLine j₂).card + (fanoLine j₂ \ fanoLine j₁).card :=
      Finset.card_union_le _ _
    have hs1 : (fanoLine j₁ \ fanoLine j₂).card = (fanoLine j₁).card - (fanoLine j₁ ∩ fanoLine j₂).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    have hs2 : (fanoLine j₂ \ fanoLine j₁).card = (fanoLine j₂).card - (fanoLine j₂ ∩ fanoLine j₁).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    have hl1 := fanoLine_card j₁
    have hl2 := fanoLine_card j₂
    have hint12 := fanoLine_inter_card hne
    have hint21 := fanoLine_inter_card hne.symm
    omega
  · -- Case k = 6: |Bc| = 1, say {j₀}; every i ∈ A misses j₀, so fanoLine j₀ ⊆ Ac has size 3 ≤ 1
    have hBc1 : Bc.card = 1 := by omega
    obtain ⟨j₀, hBceq⟩ := Finset.card_eq_one.mp hBc1
    have hline_sub : fanoLine j₀ ⊆ Ac := by
      intro i hi
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ i, ?_⟩
      intro hiA
      have hc := hincA_Bc i hiA
      rw [hk6, hBceq] at hc
      have hmem : j₀ ∈ fanoPencil i ∩ {j₀} :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, (Finset.mem_filter.mp hi).2⟩,
          Finset.mem_singleton_self j₀⟩
      have hpos : 0 < (fanoPencil i ∩ {j₀}).card := Finset.card_pos.mpr ⟨j₀, hmem⟩
      omega
    have hle := Finset.card_le_card hline_sub
    have hl3 := fanoLine_card j₀
    omega

end HeawoodMod3
