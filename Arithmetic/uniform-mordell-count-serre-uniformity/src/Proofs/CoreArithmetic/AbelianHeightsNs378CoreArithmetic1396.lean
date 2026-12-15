module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

private theorem core_arithmetic_prop_lem_1396 {S : Set ℂ} (hS : IsNormExistsPred32 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    IsNormExistsPred32 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem core_arithmetic_eq_zero_lem_322 {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (h_eq_hyp_5208 : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := core_arithmetic_eq_lem_15176 z hz
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15176 U hU
  have artin_galois_eq_lem_4258 : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 h_eq_hyp_5208.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have abs_sum_le_lem_246 : v ≠ 0 := right_ne_zero_of_mul artin_galois_eq_lem_4258
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ abs_sum_le_lem_246, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem core_arithmetic_eq_lem_15108 {O U z : ℂ} (h_eq_hyp_5208 : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_eq_hyp_5208.symm
  have core_arithmetic_eq_of_has_deriv_lem_2 : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, core_arithmetic_eq_of_has_deriv_lem_2, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem ncard_lt_lem : IsPolynomialRingsEqPred1176 := by
  intro B h_step_hyp_20848 S T hS hTS hB hT
  have h_le_hyp_9770 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have h_ideal_le_hyp_20 : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, h_prod_mem_hyp_44, U, hUT, h_eq_hyp_5208⟩ := Set.one_lt_encard_iff_nontrivial.1 h_ideal_le_hyp_20
  have hd : U - O ≠ 0 := sub_ne_zero.2 h_eq_hyp_5208.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have h_eq_hyp_6764 : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine h_le_hyp_9770.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, core_arithmetic_eq_zero_lem_322 hT h_prod_mem_hyp_44 hUT h_eq_hyp_5208 hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS h_prod_mem_hyp_44, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨h_step_hyp_3496, hz⟩, rfl⟩
          exact ⟨⟨z, h_step_hyp_3496, rfl⟩, fun h ↦ hz ⟨h_step_hyp_3496, h⟩⟩
      _ ≤ 4 := h_step_hyp_20848 _ (core_arithmetic_prop_lem_1396 hS (hTS h_prod_mem_hyp_44) (hTS hUT)) h0 h1 h_eq_hyp_6764
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, core_arithmetic_eq_lem_15108 h_eq_hyp_5208 hz.2⟩

end Corollaries.AbelianHeightsNs378
