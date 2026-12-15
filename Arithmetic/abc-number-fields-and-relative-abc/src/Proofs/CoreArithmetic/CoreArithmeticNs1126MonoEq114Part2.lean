import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

variable {A : ConvexMeasureReductionNs}

private theorem mono_eq_lem_114 : core_arithmetic_eq_lem_10314 (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => (A.B.prop_fld_2220 ℓ ⊥).trans (A.mvpoly_poly_coeff_ne_zero_lem ℓ).matrix_eq_lem_1346)

private theorem prime_mono_eq_zero_lem : Monotone (core_arithmetic_eq_lem_10314 : A.M.Sub Unit → ConvexMeasureNs1974 A) :=
  fun _ _ h => ⟨h, fun ℓ => (A.B.IsPolynomialRingsExistsPred102 ℓ).mono h⟩

private theorem core_arithmetic_eq_zero_of_prime_lem_4 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (core_arithmetic_eq_lem_10314 S).index ℓ = 0 :=
  (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_rfl

private theorem core_arithmetic_eq_lem_3022 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) :
    WittSubspaceNs50.CoreArithmeticStruct494 r fun j => core_arithmetic_eq_lem_10314 (Y j) :=
  ⟨prime_mono_eq_zero_lem.comp_antitone hY.anti, fun j => prime_mono_eq_zero_lem (hY.top j), fun j hj => by rw [hY.bot j hj, mono_eq_lem_114]⟩

private theorem core_arithmetic_eq_lem_2532 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convexMeasureDef_754 r Y Z i).1 = WittSubspaceNs50.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : ConvexMeasureNs1974 A => a.1) (fun _ _ => rfl) rfl

theorem core_arithmetic_eq_lem_21990 (good : CoreArithmeticNs710) : IsLogPrimeAbsEqZeroPred := by
  intro A r Y Z hY IsConvexMeasureExistsPred82 q hq h0 h χ h₀ w c hw e hχ
  obtain ⟨core_arithmetic_prop_lem_2620, hcmp⟩ := good A
  have key := WittSubspaceNs50.sum_le_lem_928 (core_arithmetic_eq_lem_3022 hY) (core_arithmetic_eq_lem_3022 IsConvexMeasureExistsPred82) hq (congrArg core_arithmetic_eq_lem_10314 h0) ConvexMeasureNs1974.CoreArithmeticNs3170
    (fun j => ⟨core_arithmetic_prop_lem_2620 _ (h j).1, core_arithmetic_prop_lem_2620 _ (h j).2⟩) (fun a b ha hb => (hcmp a b ha hb).1)
    (fun a b ha hb => (hcmp a b ha hb).2.1) (fun a => χ a.1 - ∑' ℓ, w ℓ * (ConvexMeasureNs1974.index a ℓ).toReal)
    (by rw [← mono_eq_lem_114]; simp only [core_arithmetic_eq_zero_of_prime_lem_4]; simpa [core_arithmetic_eq_lem_10314] using h₀) e fun a b ha hb => by
      have h1 := hχ _ _ ha.word hb.word
      have h2 := (hcmp a b ha hb).2.2 w c hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [core_arithmetic_eq_zero_of_prime_lem_4, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← core_arithmetic_eq_lem_2532]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [convexMeasureDef_754, core_arithmetic_eq_lem_10314] at this ⊢; linarith)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
