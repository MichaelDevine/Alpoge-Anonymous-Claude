module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIffPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart47
public import Proofs.ArtinGalois.CorollariesArtinGaloisMemPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsMem
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart39
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart7
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIff
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart52
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticMemPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsZmod
public import Proofs.AbelianHeights.CorollariesAbelianHeightsZmodPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNePart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart19
public import Proofs.ArtinGalois.CorollariesFinrankNatDeg
public import Proofs.AbelianHeights.CorollariesAbelianHeightsExists
public import Proofs.AbelianHeights.CorollariesFinrankLePrime

@[expose] public section

namespace Corollaries

open Module

private theorem abelian_heights_eq_lem_500 {F : Type} [Field F] (W : WeierstrassCurve F) {σ : F →+* ℂ}
    {τ : ℂ ≃+* ℂ} (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
  rw [WeierstrassCurve.map_map, hτ]

private theorem abelian_heights_eq_lem_1926 {F : Type} [Field F] {σ : F →+* ℂ} {τ : ℂ ≃+* ℂ}
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) : (τ.symm : ℂ →+* ℂ).comp σ = σ := by
  ext x
  have hx : τ (σ x) = σ x := RingHom.congr_fun hτ x
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply]
  rw [← hx, RingEquiv.symm_apply_apply, hx]

private theorem abelian_heights_eq_lem_1272 {K K' : Type} [Field K] [Field K'] (W : WeierstrassCurve K)
    (f : K →+* K') :
    jInv (W.map f) = f (jInv W) := by
  simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem abelian_heights_prop_of_finrank_prime_lem (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152)
    (hS : PrimeSpectrumIdealFinrankStruct) (h_step_hyp_12104 : IsMatrixDetEqPred2) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) {F : Type} [Field F]
    [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ}
    (hp : p.Prime) (h_eq_hyp_6426 : 144 * 480 * finrank ℚ F + 1 < p) (hcong : IsCoreArithmeticPropPred94 W₁ W₂ p)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : IsAbelianHeightsEqPred336 (W₁.map σ) L₁)
    (hL₂ : IsAbelianHeightsEqPred336 (W₂.map σ) L₂) {α : ℂ} (hα : α ∈ convexMeasureDef_76 L₁ L₂) (hα0 : α ≠ 0)
    (abs_eq_lem_1044 : ¬ IsAbelianHeightsExistsPred54 W₁ σ) : IsAbelianHeightsExistsPred86 W₁ W₂ := by
  have := Fact.mk hp
  obtain ⟨ω, t, n, h_mem_hyp_254, h_step_hyp_19594, ht, h_mem_hyp_572⟩ :=
    abelian_heights_eq_lem_2660 (abelian_heights_ne_lem_22 hL₁ abs_eq_lem_1044)
  have h_mem_hyp_3422 : ∀ β ∈ convexMeasureDef_76 L₁ L₂, β * ω ∈ convexMeasureDef_76 L₁ L₂ := fun β hβ z hz ↦ by
    rw [mul_assoc]
    exact hβ _ (h_mem_hyp_254 z hz)
  obtain ⟨e₁, e₂, he₁, he₂, hc⟩ := zmod_exists_of_prime_lem_6 hU hF W₁ W₂ hΔ₁ h_ne_zero_hyp_408 σ hp hcong
  have hH : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ →
      ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β ∈ convexMeasureDef_76 L₁ L₂ := fun τ hτ β hβ ↦
    abelian_heights_mem_lem_140 (τ := τ) hF (abelian_heights_eq_lem_500 W₁ hτ) (abelian_heights_eq_lem_500 W₂ hτ) hL₁ hL₂ hβ
  have hω : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω ∨ τ ω = t - ω := by
    intro τ hτ
    have h2 : τ ω ^ 2 = t * τ ω - n := by
      have := congrArg τ h_step_hyp_19594
      simpa only [map_pow, map_sub, map_mul, map_intCast] using this
    have h0 : (τ ω - ω) * (τ ω - (t - ω)) = 0 := by linear_combination h2 - h_step_hyp_19594
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  obtain ⟨N, val_fld_4070, h_eq_hyp_4880⟩ := core_arithmetic_eq_lem_25114 h_mem_hyp_572 hα hα0
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
      ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = u * β := fun τ hτ h_step_hyp_60050 ↦
    core_arithmetic_mem_lem_286 hα hα0 val_fld_4070 h_eq_hyp_4880 τ h_step_hyp_60050 (hH τ hτ)
      (hH τ.symm (abelian_heights_eq_lem_1926 hτ))
  obtain ⟨h_step_hyp_13862, h_step_hyp_59832⟩ := abelian_heights_eq_lem_2616 hF hL₁ hL₁ h_mem_hyp_254
  have hN := abelian_heights_ne_of_prime_zmod_lem hF hL₁ he₁ h_step_hyp_19594 ht h_mem_hyp_572 h_step_hyp_59832
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  by_cases hA : ∀ β ∈ convexMeasureDef_76 L₁ L₂,
      ∀ Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point,
      (∀ z, Ψ (matrixMatrixDef_236 _ L₁ z) = matrixMatrixDef_236 _ L₂ (β * z)) →
        ∃ a b : ZMod p, matrixZmodZmodDef_6 e₁ e₂ Ψ = a • 1 + b • matrixZmodZmodDef_6 e₁ e₁ h_step_hyp_13862
  ·
    have hp3 : 3 ≤ p := by omega
    have matrixLinearDef_1304 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω →
        ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = β := by
      intro τ hτ h_step_hyp_60050
      obtain ⟨u, hu, huH⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 τ hτ h_step_hyp_60050
      exact abelian_heights_prop_of_zmod_lem_6 hF hL₁ hL₂ hp3 he₁ he₂ h_mem_hyp_254 h_step_hyp_59832 hA τ
        (abelian_heights_eq_lem_500 W₁ hτ) (abelian_heights_eq_lem_500 W₂ hτ) (hc τ _ _ hτ) h_step_hyp_60050 hα hα0 hu huH
    obtain ⟨x, hx, hx0, h_step_hyp_59894⟩ := core_arithmetic_prop_lem_1238 σ h_step_hyp_19594 ht h_mem_hyp_3422 hα hα0 hH hω matrixLinearDef_1304
    have halg : IsAlgebraic ℚ x :=
      abelian_heights_prop_lem_558 hU hF F W₁ W₂ σ x hΔ₁ h_ne_zero_hyp_408 ⟨L₁, L₂, hL₁, hL₂, hx⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_range.mp (artin_galois_mem_lem_874 σ halg h_step_hyp_59894)
    refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, hx⟩
    rintro rfl
    exact hx0 (map_zero σ)
  ·
    push Not at hA
    obtain ⟨β₁, hβ₁, Ψ₁, h_eq_hyp_8462, hX⟩ := hA
    have h_step_hyp_5852 : IsAlgebraic ℚ α :=
      abelian_heights_prop_lem_558 hU hF F W₁ W₂ σ α hΔ₁ h_ne_zero_hyp_408 ⟨L₁, L₂, hL₁, hL₂, hα⟩
    have h12 : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ ω = ω → τ (α ^ 12) = α ^ 12 := by
      intro τ hτ h_step_hyp_60050
      obtain ⟨u, hu, huH⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 τ hτ h_step_hyp_60050
      rw [map_pow, huH α hα, mul_pow, hu, one_mul]
    obtain ⟨K, h_finite_hyp_120, h_step_hyp_49482, h_eq_hyp_7896, h_eq_hyp_6364, h_step_hyp_31946⟩ := matrix_linear_prop_of_finrank_submodule_lem_2 σ h_step_hyp_19594 h_step_hyp_5852 h12
    have : NumberField K := @NumberField.mk _ _ inferInstance h_finite_hyp_120
    let f : F →+* K := σ.codRestrict K h_eq_hyp_7896
    have hf : (algebraMap K ℂ).comp f = σ := RingHom.ext fun _ ↦ rfl
    have hfix : ∀ τ : ℂ ≃+* ℂ, (∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ x) →
        (τ : ℂ →+* ℂ).comp σ = σ ∧ τ ω = ω ∧ ∀ β ∈ convexMeasureDef_76 L₁ L₂, τ β = β := by
      intro τ hK
      have hτ : (τ : ℂ →+* ℂ).comp σ = σ := RingHom.ext fun x ↦ hK ⟨σ x, h_eq_hyp_7896 x⟩
      have h_step_hyp_60050 : τ ω = ω := hK ⟨ω, h_eq_hyp_6364⟩
      have h_exists_hyp_336 : τ α = α := hK ⟨α, h_step_hyp_31946⟩
      obtain ⟨u, -, huH⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 τ hτ h_step_hyp_60050
      have hu1 : u = 1 :=
        mul_right_cancel₀ hα0 ((huH α hα).symm.trans (h_exists_hyp_336.trans (one_mul α).symm))
      exact ⟨hτ, h_step_hyp_60050, fun β hβ ↦ by rw [huH β hβ, hu1, one_mul]⟩
    have h_step_hyp_6472 : IsZmodExistsPred10 (W₁.map f) p :=
      abelian_heights_prop_of_prime_zmod_lem_2 hU hF W₁ hΔ₁ σ (algebraMap K ℂ) f hf hp he₁ fun τ h hK ↦ by
        obtain ⟨hτ, h_step_hyp_60050, h_step_hyp_10044⟩ := hfix τ hK
        exact abelian_heights_prop_of_zmod_lem hF hL₁ hL₂ he₁ he₂ h_mem_hyp_254 h_step_hyp_59832 hN hβ₁ h_eq_hyp_8462 hX τ h
          (abelian_heights_eq_lem_500 W₂ hτ) (hc τ _ _ hτ) h_step_hyp_60050 (h_step_hyp_10044 β₁ hβ₁)
    have h_ne_zero_hyp_1772 : (W₁.map f).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero f).mpr hΔ₁
    have hj : IsIntegral ℤ (jInv (W₁.map f)) := by
      rw [abelian_heights_eq_lem_1272]
      exact (abelian_heights_prop_lem_592 h_step_hyp_12104 matrix_eq_zero_lem_168 W₁ σ hL₁ abs_eq_lem_1044).map f.toIntAlgHom
    have hle := finrank_le_of_prime_lem_4 hS (W₁.map f) h_ne_zero_hyp_1772 hp hj h_step_hyp_6472
    omega

end Corollaries
