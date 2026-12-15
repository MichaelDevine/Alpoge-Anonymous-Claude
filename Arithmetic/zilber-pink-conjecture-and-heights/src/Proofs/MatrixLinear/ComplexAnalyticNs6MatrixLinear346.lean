import Proofs.ComplexAnalytic.ComplexAnalyticNs6CoreArithmeticNs1034
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PureShimura.ComplexAnalyticNs6
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

private def matrixLinearDef_346 (g : CoreArithmeticNs1034) (τ : complexAnalyticDef_90 g) : AbelianHeightsNs14 g ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ where
  toFun := ev τ
  map_add' a b := by simp only [ev, Matrix.mul_add, Matrix.add_mul]
  map_smul' c a := by simp only [ev, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem core_arithmetic_eq_lem_16516 : SumStruct94 := by
  classical
  intro g d1 d2 _ _ τ ω t hr hsum ⟨i0, matrix_linear_eq_zero_lem_1390⟩
  set L := matrixLinearDef_346 g τ
  set E : Submodule ℂ (AbelianHeightsNs14 g ℂ) :=
    Submodule.span ℂ (Set.range fun i : {i : d1 // i ≠ i0} => ev τ (ω (.inl i.1)))
  refine ⟨E, ?_, ?_⟩
  · have h1 : Module.finrank ℂ E ≤ Fintype.card {i : d1 // i ≠ i0} := finrank_range_le_card _
    have h2 : Fintype.card {i : d1 // i ≠ i0} = Fintype.card d1 - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have h3 : 0 < Fintype.card d1 := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  · have hmem : ∀ i : d1, i ≠ i0 → ev τ (ω (.inl i)) ∈ E := fun i hi =>
      Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    have hrel : ∑ i, t (.inl i) • ev τ (ω (.inl i)) = 0 := by
      have h := congrArg L hsum
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h
      simp only [map_smul] at h
      change ∑ i, t (.inl i) • ev τ (ω (.inl i)) + ∑ i, t (.inr i) • ev τ (ω (.inr i)) = 0 at h
      simpa only [hr, smul_zero, Finset.sum_const_zero, add_zero] using h
    have h_step_hyp_23884 : ev τ (ω (.inl i0)) ∈ E := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hrel
      have h_prod_mem_hyp_4 : ∑ i ∈ Finset.univ.erase i0, t (.inl i) • ev τ (ω (.inl i)) ∈ E :=
        Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (hmem i (Finset.ne_of_mem_erase hi))
      have heq : ev τ (ω (.inl i0)) =
          -(t (.inl i0))⁻¹ • ∑ i ∈ Finset.univ.erase i0, t (.inl i) • ev τ (ω (.inl i)) := by
        have h' := eq_neg_of_add_eq_zero_left hrel
        calc ev τ (ω (.inl i0)) = (t (.inl i0))⁻¹ • (t (.inl i0) • ev τ (ω (.inl i0))) := by
              rw [smul_smul, inv_mul_cancel₀ matrix_linear_eq_zero_lem_1390, one_smul]
          _ = _ := by rw [h', smul_neg, neg_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ h_prod_mem_hyp_4
    have hsub : Set.range ω ⊆ E.comap L := by
      rintro _ ⟨j, rfl⟩
      show ev τ (ω j) ∈ E
      rcases j with i | i
      · by_cases h : i = i0
        · subst h; exact h_step_hyp_23884
        · exact hmem i h
      · rw [hr i]; exact E.zero_mem
    intro b hb
    exact Submodule.span_le.mpr hsub hb

end PureShimura.ComplexAnalyticNs6
