module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart3

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs176
namespace ConvexMeasureNs118

structure CombinatoricsGraphMetricNs2 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure CombinatoricsGraphMetricNs4 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  core_arithmetic_eq_lem_20108 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ h_step_hyp_19362 : F → ℝ} {y y' : F}

theorem CombinatoricsGraphMetricNs2.combinatorics_graph_exists_lem_216 (h : CombinatoricsGraphMetricNs2 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, CombinatoricsGraphMetricNs4 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem CombinatoricsGraphMetricNs4.combinatorics_graph_le_lem_1060 (h : CombinatoricsGraphMetricNs4 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.core_arithmetic_eq_lem_20108 z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem CombinatoricsGraphMetricNs4.integral_le_lem (h : CombinatoricsGraphMetricNs4 𝓕 π Λ ε Ψ y) (h' : CombinatoricsGraphMetricNs4 𝓕 π Λ ε h_step_hyp_19362 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (IsSumZmodLePred8 : (Ψ y - h_step_hyp_19362 y) - (Ψ y' - h_step_hyp_19362 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.core_arithmetic_eq_lem_20108 y' h'.mem
  have s2 := h'.core_arithmetic_eq_lem_20108 y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have abelianHeightsDef_526 := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have core_arithmetic_le_lem_3474 : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3474 (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [CoreArithmeticNs176 X] [MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) X]
  [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X]
  (fix : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty)
include fix

theorem combinatorics_graph_le_lem_770 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) (p : X) : proj (IsConvexMeasureIffPred14 X Z) p ∈ IsConvexMeasureIffPred14 X Z :=
  abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 fix Z) p

theorem combinatorics_graph_le_lem_1946 (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) (p q : X) :
    dist p (proj (IsConvexMeasureIffPred14 X Z) p) ≤ dist p q + dist q (proj (IsConvexMeasureIffPred14 X Z) q) :=
  (convex_measure_le_lem_2912 (convex_measure_le_lem_196 fix Z) p (combinatorics_graph_le_lem_770 fix Z q)).trans (dist_triangle _ _ _)

theorem sum_le_lem_1558 {β : Type} (J : β → Finset CombinatoricsGraphNs16) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (convex_measure_le_lem_876 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem combinatorics_graph_eq_of_disjoint_lem_36 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset CombinatoricsGraphNs16}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem combinatorics_graph_prop_of_disjoint_lem_4 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset CombinatoricsGraphNs16} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : SchemesCurvesNs400 CombinatoricsGraphNs16, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_step_hyp_36736 : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (core_arithmetic_prop_lem_402 : ∀ s, CombinatoricsGraphMetricNs2 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (IsSumZmodLePred8 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (core_arithmetic_prop_lem_402 .univ).combinatorics_graph_exists_lem_216 ne hε
  have sum_ne_zero_of_abs_lem : ∀ i, dist (π y) (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (core_arithmetic_prop_lem_402 (Finset.univ.erase i)).combinatorics_graph_exists_lem_216 ne hε
    have orbit := convex_measure_le_lem_1494 fix (coreArithmeticDef_826 ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← h_step_hyp_36736, dist_comm]
        exact hy'.combinatorics_graph_le_lem_1060 hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [combinatorics_graph_le_lem_1946 fix (coreArithmeticDef_826 ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.integral_le_lem hy' hΛ hε.le ha (IsSumZmodLePred8 i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 ∅)) (π y), ?_, ?_⟩
  · rw [← convex_measure_eq_lem_684]
    exact combinatorics_graph_le_lem_770 fix _ _
  have sum_eq_lem_1098 := sum_le_lem_1558 fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [combinatorics_graph_eq_of_disjoint_lem_36 hI] at sum_eq_lem_1098
  refine sum_eq_lem_1098.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (sum_ne_zero_of_abs_lem i) 2).trans ?_)
  simp

end ConvexMeasureNs118
end PlacedTensorLiouville
