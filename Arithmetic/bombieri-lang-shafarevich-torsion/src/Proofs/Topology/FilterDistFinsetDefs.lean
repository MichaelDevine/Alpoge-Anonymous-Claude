module

public import Proofs.Measure.MeasureSubgroupFilter

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
open AuxNs355
namespace AuxNs549

structure AuxNs2831 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure AuxNs6763 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  aux_sym_8652 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ h_step_17131 : F → ℝ} {y y' : F}

theorem AuxNs2831.aux_exists_lem_264 (h : AuxNs2831 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, AuxNs6763 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, aux_sym_3679⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem AuxNs6763.dist_le_lem_136 (h : AuxNs6763 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have aux_sym_8652 := h.aux_sym_8652 z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem AuxNs6763.aux_le_lem_87 (h : AuxNs6763 𝓕 π Λ ε Ψ y) (h' : AuxNs6763 𝓕 π Λ ε h_step_17131 y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (aux_sym_10973 : (Ψ y - h_step_17131 y) - (Ψ y' - h_step_17131 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.aux_sym_8652 y' h'.mem
  have s₂ := h'.aux_sym_8652 y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have aux_sym_1413 : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! aux_sym_7269
  nlinarith [mul_pos (sub_pos.2 aux_sym_7269) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [AuxNs355 X] [MulAction (aux_sym_4202 aux_sym_247) X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X]
  (fix : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty)
include fix

theorem aux_mem_lem_697 (Z : aux_sym_384 aux_sym_247) (p : X) : proj (aux_decl_759 X Z) p ∈ aux_decl_759 X Z :=
  ((aux_lem_20990 _ p).choose_spec (aux_lem_1412 fix Z)).1

theorem dist_le_lem_241 (Z : aux_sym_384 aux_sym_247) (p q : X) :
    dist p (proj (aux_decl_759 X Z) p) ≤ dist p q + dist q (proj (aux_decl_759 X Z) q) := by
  have aux_sym_3679 := ((aux_lem_20990 _ p).choose_spec (aux_lem_1412 fix Z)).2 _ (aux_mem_lem_697 fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) aux_sym_3679

theorem dist_sum_le_of_finset_lem_14 {β : Type} (J : β → Finset aux_sym_247) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (aux_decl_759 X (aux_sym_3124 (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (aux_decl_759 X (aux_sym_3124 (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (dist_le_of_finset_lem_2 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem finset_i_union_eq_lem_2 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem dist_card_le_of_finset_lem {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : aux_sym_4202 aux_sym_247, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (h_step_32432 : ∀ (g : aux_sym_4202 aux_sym_247) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (aux_sym_1205 : ∀ s, AuxNs2831 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ aux_sym_472 (aux_sym_3124 (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (aux_sym_10973 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (aux_sym_1205 s).aux_exists_lem_264 ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (aux_decl_759 X (aux_sym_3124 (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    dist_le_lem_135 fix _ _ _ fun g hg => by
      rw [← h_step_32432, dist_comm]
      exact (hy s).dist_le_lem_136 hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (aux_decl_759 X (aux_sym_3124 ∅)) (π (y .univ)),
    aux_eq_lem_1435 (X := X) ▸ aux_mem_lem_697 fix _ _, ?_⟩
  rw [← finset_i_union_eq_lem_2 hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (dist_sum_le_of_finset_lem_14 fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have aux_sym_3679 := (hy .univ).aux_le_lem_87 (hy (Finset.univ.erase i)) hΛ hε.le ha (aux_sym_10973 i _ (hy _).mem _ (hy _).mem)
  linarith [dist_le_lem_241 fix (aux_sym_3124 ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end AuxNs549
end aux_sym_4249
