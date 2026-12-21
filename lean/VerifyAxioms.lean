import InducedAFK
import HeawoodMod3

/-!
# Exhaustive Axiom Audit for `InducedAFK` and `HeawoodMod3`

Prints the foundational axiom dependencies of **every** public declaration in `InducedAFK.lean`
and `HeawoodMod3.lean`. Every declaration must depend strictly on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]` (or a subset thereof), with zero `sorryAx` and zero
`Lean.ofReduceBool` / `Lean.trustCompiler`.
-/

-- Part 1–4 declarations of InducedAFK (41 declarations total)
#print axioms InducedAFK.bernsteinTerm
#print axioms InducedAFK.betaBinomWeight
#print axioms InducedAFK.choose_absorb_left
#print axioms InducedAFK.choose_absorb_right
#print axioms InducedAFK.sum_Icc_sub
#print axioms InducedAFK.hasDerivAt_bernstein_interior
#print axioms InducedAFK.hasDerivAt_bernstein_top
#print axioms InducedAFK.hasDerivAt_tail_bernstein
#print axioms InducedAFK.continuous_bernsteinTerm
#print axioms InducedAFK.betaBinomWeight_eq_tail_sum
#print axioms InducedAFK.bernsteinTerm_nonneg
#print axioms InducedAFK.betaBinomWeight_nonneg
#print axioms InducedAFK.betaBinomWeight_antitone
#print axioms InducedAFK.sum_bernsteinTerm_eq_one
#print axioms InducedAFK.betaBinomWeight_sum_eq_one
#print axioms InducedAFK.betaBinomWeight_zero_le
#print axioms InducedAFK.betaBinomWeight_mod_zero_ge
#print axioms InducedAFK.betaBinomWeight_mod_res_ge
#print axioms InducedAFK.davenport_peeling
#print axioms InducedAFK.inducedDeg
#print axioms InducedAFK.inducedDeg_eq_induce_degree
#print axioms InducedAFK.subsetWeight
#print axioms InducedAFK.sum_powerset_bernstein
#print axioms InducedAFK.sum_powerset_card_bernstein
#print axioms InducedAFK.sum_powerset_marginal
#print axioms InducedAFK.subsetWeight_nonneg
#print axioms InducedAFK.sum_subsetWeight_eq_one
#print axioms InducedAFK.expected_subset_card
#print axioms InducedAFK.expected_vertex_good
#print axioms InducedAFK.exists_ge_of_weighted_avg
#print axioms InducedAFK.bipartite_induced_afk_margin
#print axioms InducedAFK.bipartite_induced_afk_exists
#print axioms InducedAFK.bipartite_induced_afk_linear
#print axioms InducedAFK.bipartite_induced_afk
#print axioms InducedAFK.davenport_vebk_slope_nonneg
#print axioms InducedAFK.bipartite_induced_afk_linear_decimal
#print axioms InducedAFK.bipartite_induced_afk_symm
#print axioms InducedAFK.bipartite_degree_eq_filter
#print axioms InducedAFK.bipartite_induced_afk_fintype
#print axioms InducedAFK.hDav_mod2
#print axioms InducedAFK.bipartite_induced_afk_mod2

-- All public declarations of HeawoodMod3 (24 declarations total)
#print axioms HeawoodMod3.fanoDiffSet
#print axioms HeawoodMod3.heawoodCompDiffSet
#print axioms HeawoodMod3.fanoInc
#print axioms HeawoodMod3.fanoLine
#print axioms HeawoodMod3.fanoPencil
#print axioms HeawoodMod3.leftPart
#print axioms HeawoodMod3.rightPart
#print axioms HeawoodMod3.heawoodCompGraph
#print axioms HeawoodMod3.mem_fanoDiffSet_iff_not_mem_comp
#print axioms HeawoodMod3.heawoodCompGraph_adj_inl_inr
#print axioms HeawoodMod3.heawoodCompGraph_adj_inr_inl
#print axioms HeawoodMod3.card_filter_add_card_filter_not
#print axioms HeawoodMod3.fin7_sub_eq_iff
#print axioms HeawoodMod3.fin7_sub_eq_iff_add
#print axioms HeawoodMod3.fanoLine_eq
#print axioms HeawoodMod3.fanoPencil_eq
#print axioms HeawoodMod3.fanoLine_card
#print axioms HeawoodMod3.fanoPencil_card
#print axioms HeawoodMod3.fanoLine_inter_card
#print axioms HeawoodMod3.heawoodCompGraph_bipartite
#print axioms HeawoodMod3.heawoodCompGraph_four_regular
#print axioms HeawoodMod3.induce_degree_inl
#print axioms HeawoodMod3.induce_degree_inr
#print axioms HeawoodMod3.heawoodCompGraph_no_mod3_induced
