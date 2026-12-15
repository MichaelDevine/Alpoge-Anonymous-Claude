module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGalois904

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2288

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.CoreArithmeticNs202

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem artin_galois_le_lem_1486 {ι : Type} [Fintype ι] [DecidableEq ι] (D : ArtinGaloisNs2992 F) {h_step_hyp_10282 K0 : ℕ} {η β₀ : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (n : ArtinGaloisStruct242 D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = convexMeasureDef_462 k
    · simp only [absDef_286, hτ, ↓reduceIte]
      exact h_step_hyp_7150.core_arithmetic_le_lem_1050 _ _ _
    · simp only [absDef_286, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [absDef_286]
    exact h_step_hyp_7150.prop_fld_248 _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem artin_galois_eq_zero_lem_752 {ι : Type} [Fintype ι] [DecidableEq ι] (D : ArtinGaloisNs2992 F) {h_step_hyp_10282 K0 : ℕ} {η β₀ : ℝ}
    (h_step_hyp_7150 : InjLogStruct D h_step_hyp_10282 K0 η β₀) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (n : ArtinGaloisStruct242 D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : h_step_hyp_10282 ≤ j) : absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = convexMeasureDef_462 k
    · simp only [absDef_286, hτ, ↓reduceIte, matrixLinearDef_60]
      by_contra coeff_ne_zero_of_val_lem
      have := (h_step_hyp_7150.g_supp _ _ _ coeff_ne_zero_of_val_lem).1
      omega
    · simp only [absDef_286, hτ, ↓reduceIte]
  · simp only [absDef_286, matrixLinearDef_60]
    by_contra coeff_ne_zero_of_val_lem
    have := (h_step_hyp_7150.prop_fld_130 _ _ _ _ coeff_ne_zero_of_val_lem).1
    omega

omit [IsGalois ℚ L] in
theorem artin_galois_le_lem_1024 {ι : Type} [Fintype ι] [DecidableEq ι] (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 : ℕ) (η : ℝ)
    (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ artinGaloisDef_904 L D h_step_hyp_10282 η convexMeasureDef_462 num start τ u := by
  unfold artinGaloisDef_904 supp_subset_lem_56
  apply Finset.sum_nonneg
  intro i _
  unfold coreArithmeticDef_2130
  split_ifs
  · simp only [coreArithmeticDef_276]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [absDef_406, injDef_18]
  · exact le_rfl

end ArtinDedekindLSeries.ArtinGaloisNs2288
