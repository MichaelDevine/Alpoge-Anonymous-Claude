module

public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open Module Corollaries.WittSubspaceNs402 ComplexConjugate

private lemma core_arithmetic_prop_of_norm_lem_4 {S : Set ℂ} (hS : IsNormExistsPred32 S)
    {α : ℂ} (β : ℂ) {r : ℚ} (hα : ‖α‖ = r) :
    IsNormExistsPred32 ((fun z ↦ α * z + β) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨q, hq⟩ := hS z hz z' hz'
  exact ⟨r * q, by rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, hq]; push_cast; ring⟩

variable {K : Type} [Field K] [NumberField K]

private lemma core_arithmetic_prop_lem_2586 {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) {S : Set ℂ} (hS : IsNormExistsPred32 S) :
    IsPolynomialRingsExistsPred344 σ (τ ⁻¹' S) := by
  intro x hx y hy
  obtain ⟨q, hq⟩ := hS _ hx _ hy
  refine ⟨q, τ.injective ?_⟩
  rw [map_mul, hτ, Complex.mul_conj', map_sub, hq, map_pow, map_ratCast]
  push_cast
  rfl

private lemma core_arithmetic_prop_of_ncard_lem {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) (hC : IsPolynomialRingsNeZeroPred42) {S : Set ℂ} {α β : ℂ} (hα : α ≠ 0)
    {B : ℕ} (h_step_hyp_47216 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B) :
    IsNcardAbsEqZeroPred4 σ (τ ⁻¹' ((fun z ↦ α * z + β) '' S)) B := by
  intro a b c d coeff_ne_zero_of_val_lem
  have hne' : (τ a, τ b, τ c, τ d) ≠ (0, 0, 0, 0) := by
    contrapose! coeff_ne_zero_of_val_lem
    simp only [Prod.mk.injEq, map_eq_zero_iff τ τ.injective] at coeff_ne_zero_of_val_lem ⊢
    exact coeff_ne_zero_of_val_lem
  let T := {z ∈ S | τ a * (α * z + β) * conj (α * z + β) + τ b * (α * z + β) +
    τ c * conj (α * z + β) + τ d = 0}
  have hT : T.encard ≤ B :=
    h_step_hyp_47216 T (Set.sep_subset _ _) (hC α β _ _ _ _ T hα hne' fun z hz ↦ hz.2)
  refine le_trans ?_ hT
  rw [← τ.injective.encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun z ↦ α * z + β) T)
  rintro _ ⟨x, ⟨⟨z, hz, hzx⟩, hx⟩, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  have h := congrArg τ hx
  simp only [map_add, map_mul, hτ, map_zero] at h
  simp only at hzx
  rw [hzx]
  exact h

theorem ncard_exists_lem_8 : IsPolynomialRingsEqPred584 := by
  intro hU hQ hI hC B N hCB zmodDef_324 S hS hlt
  by_cases h_ncard_exists_hyp : ∃ T ⊆ S, B < T.encard ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)
  · obtain ⟨T, hTS, hT, h_step_hyp_22504⟩ := h_ncard_exists_hyp
    exact zmodDef_324 S T hS hTS hT h_step_hyp_22504
  exfalso
  have h_step_hyp_47216 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B :=
    fun T hTS h ↦ not_lt.1 fun hB ↦ h_ncard_exists_hyp ⟨T, hTS, hB, h⟩
  have hB : (B : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : B ≤ B + N + 1)) hlt
  have hN : (N : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : N ≤ B + N + 1)) hlt
  obtain ⟨U, O, hU', hO, h_mem_hyp_2976⟩ := Set.one_lt_encard_iff.1
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ B + N + 1)) hlt)
  set α : ℂ := (U - O)⁻¹ with h_step_hyp_17980
  have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.2 h_mem_hyp_2976)
  let w : ℂ → ℂ := fun z ↦ α * z + (-O * α)
  have h_step_hyp_33738 : α * (U - O) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 h_mem_hyp_2976)
  have hw : Function.Injective w := fun z z' h ↦ mul_left_cancel₀ hα (add_right_cancel h)
  obtain ⟨q, hq⟩ := hS U hU' O hO
  have hS₁ : IsNormExistsPred32 (w '' S) :=
    core_arithmetic_prop_of_norm_lem_4 hS (-O * α) (r := q⁻¹) (by
      rw [h_step_hyp_17980, norm_inv, hq]; push_cast; rfl)
  by_cases h_eq_hyp_6764 : ∀ z ∈ S, (w z).im = 0
  · refine hB.not_ge (h_step_hyp_47216 S subset_rfl (hC α (-O * α) 0 1 (-1) 0 S hα (by simp) ?_))
    intro z hz
    rw [Complex.conj_eq_iff_im.2 (h_eq_hyp_6764 z hz)]
    ring
  obtain ⟨z₀, hz₀, core_arithmetic_eq_of_has_deriv_lem⟩ := not_forall₂.1 h_eq_hyp_6764
  have h0 : (0 : ℂ) ∈ w '' S := ⟨O, hO, by simp only [w]; ring⟩
  have h1 : (1 : ℂ) ∈ w '' S := ⟨U, hU', by simp only [w]; linear_combination h_step_hyp_33738⟩
  obtain ⟨k, hk, submodule_le_lem_172⟩ := hU _ hS₁ h0 h1 ⟨w z₀, ⟨z₀, hz₀, rfl⟩, core_arithmetic_eq_of_has_deriv_lem⟩
  obtain ⟨K, _, _, σ, τ, hτ, hfix, hsurj⟩ := hQ k hk
  have hrange : w '' S ⊆ Set.range τ := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := submodule_le_lem_172 u hu
    exact hsurj a b
  have h_step_hyp_29738 : ∀ x, σ (σ x) = x := fun x ↦ τ.injective (by rw [hτ, hτ, Complex.conj_conj])
  obtain ⟨x₀, hx₀⟩ := hrange ⟨z₀, hz₀, rfl⟩
  have h_exists_hyp_296 : ∃ x, σ x ≠ x := ⟨x₀, fun h ↦ core_arithmetic_eq_of_has_deriv_lem (Complex.conj_eq_iff_im.1 (by
    rw [← hx₀, ← hτ, h]))⟩
  have hcard : (τ ⁻¹' (w '' S)).encard = S.encard := by
    rw [← τ.injective.encard_image, Set.image_preimage_eq_of_subset hrange, hw.encard_image]
  refine hN.not_ge (hcard ▸ hCB K σ _ (hI K σ h_step_hyp_29738 hfix h_exists_hyp_296) (core_arithmetic_prop_lem_2586 hτ hS₁)
    (core_arithmetic_prop_of_ncard_lem hτ hC hα h_step_hyp_47216))

end Corollaries.AbelianHeightsNs378
