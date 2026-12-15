import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs356
variable {A : ConvexMeasureReductionNs} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}

theorem matrix_eq_lem_1782 (S S' : A.M.Sub Unit) : A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ S') = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ S' := by
  have h := A.B.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ (1 : Matrix Unit Unit ℤ) S S'
  have hc : matrixMatrixDef_262 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [hc] at h
  simpa only [CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using h

theorem matrix_eq_lem_1346 : A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub Unit) = ⊥ := by
  rw [A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).matrix_eq_lem_1346]

theorem mono_eq_lem_114 : core_arithmetic_eq_lem_10314 (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => matrix_eq_lem_1346 ℓ)

theorem prime_mono_eq_zero_lem : Monotone (core_arithmetic_eq_lem_10314 : A.M.Sub Unit → ConvexMeasureNs1974 A) := fun _ _ h => ⟨h, fun ℓ => (A.B.IsPolynomialRingsExistsPred102 ℓ).mono h⟩

theorem core_arithmetic_eq_lem_3022 {r : ℕ} {Y : ℤ → A.M.Sub Unit} (hY : WittSubspaceNs50.CoreArithmeticStruct494 r Y) :
    WittSubspaceNs50.CoreArithmeticStruct494 r fun j => core_arithmetic_eq_lem_10314 (Y j) :=
  ⟨prime_mono_eq_zero_lem.comp_antitone hY.anti, fun j => prime_mono_eq_zero_lem (hY.top j), fun j hj => by rw [hY.bot j hj, mono_eq_lem_114]⟩

theorem core_arithmetic_eq_lem_2532 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) : (convexMeasureDef_754 r Y Z i).1 = WittSubspaceNs50.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : ConvexMeasureNs1974 A => a.1) (fun _ _ => rfl) rfl

theorem convex_measure_eq_of_prime_lem_40 {r : ℕ} {Y Z : ℤ → A.M.Sub Unit} (i : ℤ) :
    (convexMeasureDef_754 r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.B.IsPolynomialRingsExistsPred102 ℓ (Y j ⊓ Z (i - j)) := by
  simp only [matrix_eq_lem_1782]
  exact Finset.apply_sup_eq_sup_comp (fun a : ConvexMeasureNs1974 A => a.2 ℓ) (fun _ _ => rfl) rfl

def integralDef_2 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.B.IsPolynomialRingsExistsPred102 ℓ (y.step a ⊓ z.step (c - a)))

theorem surj_integral_eq_lem (y z : A.M.F) : A.B.suppSumDef ℓ y z = ∫ c, (integralDef_2 ℓ y z c).toReal := rfl

theorem convex_measure_eq_lem_3968 (hδ : 0 < δ) (hy : ConvexMeasureNs1194 y δ R) (hz : ConvexMeasureNs1194 z δ R) (c : ℝ) : integralDef_2 ℓ y z c =
    (convexMeasureDef_754 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).index ℓ := by
  classical
  rw [integralDef_2, ConvexMeasureNs1974.index, core_arithmetic_eq_lem_2532, ← hy.convex_measure_eq_lem_718 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_le_lem_3936 _ (Finset.sup_le fun a _ => ?_))
  · simp only [convex_measure_eq_of_prime_lem_40, Finset.sup_image, Function.comp_def, hz.convex_measure_eq_lem_6084 hδ, le_refl]
  · refine ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (hy.convex_measure_le_lem_1388 hδ c a)).trans ?_
    rw [hz.convex_measure_eq_lem_6084 hδ, matrix_eq_lem_1782]
    exact (WittSubspaceNs50.abs_le_lem_564 (core_arithmetic_eq_lem_3022 (hy.convex_measure_eq_lem_4710 hδ le_rfl).1) (core_arithmetic_eq_lem_3022 (hz.convex_measure_eq_lem_4710 hδ le_rfl).1).anti _ _).2 ℓ

end ConvexMeasureNs356

open ConvexMeasureNs356 in
theorem convex_measure_eq_lem_5936 : ConvexMeasureNs356 := by
  intro A ℓ y z δ R hδ hy hz
  obtain ⟨hY, hy'⟩ := hy.convex_measure_eq_lem_4710 hδ le_rfl
  obtain ⟨IsConvexMeasureExistsPred82, hz'⟩ := hz.convex_measure_eq_lem_4710 hδ le_rfl
  simp only [surj_integral_eq_lem, convex_measure_eq_lem_3968 ℓ hδ hy hz]
  refine sum_mem_of_integral_lem hδ (fun i => ((convexMeasureDef_754 _ _ _ i).index ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((WittSubspaceNs50.abs_le_lem_564 (core_arithmetic_eq_lem_3022 hY) (core_arithmetic_eq_lem_3022 IsConvexMeasureExistsPred82).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (le_top.trans hy'.ge))
      ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono (le_top.trans (hz'.ge.trans (IsConvexMeasureExistsPred82.anti (by omega)))))
  · rw [core_arithmetic_eq_lem_2532, WittSubspaceNs50.abs_lt_lem_342 IsConvexMeasureExistsPred82 (not_le.1 h), matrix_eq_lem_1346]
    exact bot_le

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
