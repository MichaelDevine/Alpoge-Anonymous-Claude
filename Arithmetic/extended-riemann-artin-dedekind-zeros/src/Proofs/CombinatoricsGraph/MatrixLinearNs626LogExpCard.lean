module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs626

theorem log_exp_card_le_lem_42 {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    PlacedTensorLiouville.ComplexAnalyticNs196.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have h_le_hyp_1950 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with IsConvexMeasureExistsPred82
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨h_step_hyp_41136⟩ := (inferInstance : Nonempty Ω)
  have h_lt_hyp_530 : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y h_step_hyp_41136, hs h_step_hyp_41136⟩
  have hpr : ∀ a, PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem
    congr 3
  have h_lt_hyp_1192 : ∀ a ∈ I, 0 < PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ h_le_hyp_1950
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have h_eq_hyp_8354 : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have matrix_linear_le_lem_796 : ∑ a ∈ I, PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq h_le_hyp_1950.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have matrix_linear_exists_lem_288 : ∀ a ∈ I, Real.negMulLog (PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a)) ≤
      PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Φ a + PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a)) := by
    intro a ha
    set p := PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a)
    have hp : 0 < p := h_lt_hyp_1192 a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos h_lt_hyp_530 hp)
    have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos h_lt_hyp_530 hp).ne', Real.log_exp,
      Real.log_mul h_lt_hyp_530.ne' hp.ne'] at diff_on_diff_exists_lem_8
    have h2 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have h_step_hyp_19578 : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : PlacedTensorLiouville.ComplexAnalyticNs196.H Y = ∑ a ∈ I, Real.negMulLog (PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a)) := by
    unfold PlacedTensorLiouville.ComplexAnalyticNs196.H
    rfl
  rw [hH, h_eq_hyp_8354]
  calc ∑ a ∈ I, Real.negMulLog (PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Φ a + PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a))) := Finset.sum_le_sum matrix_linear_exists_lem_288
    _ = ∑ a ∈ I, PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        matrix_linear_le_lem_796, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one h_lt_hyp_530).mpr h_step_hyp_19578
      linarith

end ArtinDedekindLSeries.Filter.MatrixLinearNs626
