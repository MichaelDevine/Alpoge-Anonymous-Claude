module

public import Proofs.Measure.MeasureSubgroupFilter5

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
open AuxNs355
namespace AuxNs549

structure AuxNs2831 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure AuxNs6763 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  aux_sym_8652 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ h_step_17131 : F → ℝ} {y y' : F}

theorem AuxNs2831.aux_exists_lem_264 (h : AuxNs2831 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, AuxNs6763 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, aux_sym_7269⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem AuxNs6763.dist_le_lem_136 (h : AuxNs6763 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.aux_sym_8652 z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem AuxNs6763.aux_le_lem_87 (h : AuxNs6763 𝓕 π Λ ε Ψ y) (h' : AuxNs6763 𝓕 π Λ ε h_step_17131 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (aux_sym_10973 : (Ψ y - h_step_17131 y) - (Ψ y' - h_step_17131 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.aux_sym_8652 y' h'.mem
  have s2 := h'.aux_sym_8652 y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have aux_sym_6612 := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have aux_sym_5663 : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left aux_sym_5663 (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [AuxNs355 X] [MulAction (aux_sym_4202 aux_sym_247) X]
  [IsIsometricSMul (aux_sym_4202 aux_sym_247) X]
  (fix : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty)
include fix

theorem aux_mem_lem_697 (Z : aux_sym_384 aux_sym_247) (p : X) : proj (aux_decl_759 X Z) p ∈ aux_decl_759 X Z :=
  aux_sym_5184 (aux_lem_1412 fix Z) p

theorem dist_le_lem_241 (Z : aux_sym_384 aux_sym_247) (p q : X) :
    dist p (proj (aux_decl_759 X Z) p) ≤ dist p q + dist q (proj (aux_decl_759 X Z) q) :=
  (dist_le_lem_261 (aux_lem_1412 fix Z) p (aux_mem_lem_697 fix Z q)).trans (dist_triangle _ _ _)

theorem dist_sum_le_of_finset_lem_14 {β : Type} (J : β → Finset aux_sym_247) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (aux_decl_759 X (aux_sym_3124 (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (aux_decl_759 X (aux_sym_3124 (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (dist_le_of_finset_lem_2 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem finset_i_union_eq_lem_2 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem dist_card_le_of_finset_lem {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset aux_sym_247} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : aux_sym_4202 aux_sym_247, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_step_32432 : ∀ (g : aux_sym_4202 aux_sym_247) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (aux_sym_1205 : ∀ s, AuxNs2831 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ aux_sym_472 (aux_sym_3124 (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (aux_sym_10973 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (aux_sym_1205 .univ).aux_exists_lem_264 ne hε
  have aux_sym_3679 : ∀ i, dist (π y) (proj (aux_decl_759 X (aux_sym_3124 ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (aux_sym_1205 (Finset.univ.erase i)).aux_exists_lem_264 ne hε
    have orbit := dist_le_lem_135 fix (aux_sym_3124 ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← h_step_32432, dist_comm]
        exact hy'.dist_le_lem_136 hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [dist_le_lem_241 fix (aux_sym_3124 ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.aux_le_lem_87 hy' hΛ hε.le ha (aux_sym_10973 i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (aux_decl_759 X (aux_sym_3124 ∅)) (π y), ?_, ?_⟩
  · rw [← aux_eq_lem_1435]
    exact aux_mem_lem_697 fix _ _
  have aux_sym_4847 := dist_sum_le_of_finset_lem_14 fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [finset_i_union_eq_lem_2 hI] at aux_sym_4847
  refine aux_sym_4847.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (aux_sym_3679 i) 2).trans ?_)
  simp

end AuxNs549
end aux_sym_4249
