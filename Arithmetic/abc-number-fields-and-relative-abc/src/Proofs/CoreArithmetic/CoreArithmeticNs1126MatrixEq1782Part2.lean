import Proofs.CoreArithmetic.CoreArithmeticNs1126CoreArithmeticNs710Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart8

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs710
variable {A : ConvexMeasureReductionNs}

theorem matrix_eq_lem_1782 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ S') = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ S' := by
  have h1 : matrixMatrixDef_262 A.F (1 : Matrix Unit Unit ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simpa only [h1, CoreArithmeticNs170.Sub.matrix_eq_lem_2506] using A.B.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ 1 S S'

theorem matrix_eq_of_prime_lem_12 (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.matrixMatrixPrimeDef ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.convex_measure_eq_lem_4092 S') =
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ S') := by
  have : matrixMatrixDef_262 A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matrixMatrixDef_262]
  rw [CoreArithmeticNs2482.matrixMatrixPrimeDef, this, A.B.prop_fld_1888, CoreArithmeticNs170.Sub.matrix_eq_lem_624, CoreArithmeticNs170.Sub.matrix_eq_lem_624]
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem core_arithmetic_eq_lem_15058 {S S' : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) (h' : A.ConvexMeasureNs104 S') :
    ConvexMeasureNs1732 fun ℓ => (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊔ S')) (A.B.IsPolynomialRingsExistsPred102 ℓ S ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ S') := by
  simp only [← matrix_eq_of_prime_lem_12]
  exact A.dg.summable _ _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 h h')

theorem core_arithmetic_eq_zero_of_prime_lem_4 (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (core_arithmetic_eq_lem_10314 S).index ℓ = 0 :=
  (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 le_rfl

theorem prime_eq_lem_234 {S : A.M.Sub Unit} (h : A.ConvexMeasureNs104 S) : (core_arithmetic_eq_lem_10314 S).CoreArithmeticNs3170 :=
  ⟨h, fun _ => le_rfl, ConvexMeasureNs1732.mvpoly_poly_eq_lem_20.mono fun ℓ => (core_arithmetic_eq_zero_of_prime_lem_4 S ℓ).le⟩

variable {a b : ConvexMeasureNs1974 A}

theorem core_arithmetic_eq_of_prime_lem_70 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) (ℓ : Nat.Primes) :
    (a ⊔ b).index ℓ + (a ⊓ b).index ℓ =
      a.index ℓ + b.index ℓ + (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (a.1 ⊔ b.1)) (A.B.IsPolynomialRingsExistsPred102 ℓ a.1 ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ b.1) := by
  have hle : A.B.IsPolynomialRingsExistsPred102 ℓ a.1 ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ b.1 ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (a.1 ⊔ b.1) := (A.B.IsPolynomialRingsExistsPred102 ℓ).mono.le_map_sup _ _
  simp only [ConvexMeasureNs1974.index, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [matrix_eq_lem_1782, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.core_arithmetic_eq_lem_17832 (ha.le ℓ) (hb.le ℓ), add_comm]

theorem CoreArithmeticNs3170.abs_eq_lem_14 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) : (a ⊔ b).CoreArithmeticNs3170 where
  word := CoreArithmeticNs170.ConvexMeasureNs104.sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (core_arithmetic_eq_lem_15058 ha.word hb.word)).mono fun ℓ =>
    le_self_add.trans (core_arithmetic_eq_of_prime_lem_70 ha hb ℓ).le

theorem CoreArithmeticNs3170.convex_measure_prop_lem_8 (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) : (a ⊓ b).CoreArithmeticNs3170 where
  word := CoreArithmeticNs170.ConvexMeasureNs104.inf ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (matrix_eq_lem_1782 ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (core_arithmetic_eq_lem_15058 ha.word hb.word)).mono fun ℓ =>
    le_add_self.trans (core_arithmetic_eq_of_prime_lem_70 ha hb ℓ).le

theorem sum_eq_of_log_prime_lem (ha : a.CoreArithmeticNs3170) (hb : b.CoreArithmeticNs3170) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).index ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).index ℓ).toReal =
      ∑' ℓ, w ℓ * (a.index ℓ).toReal + ∑' ℓ, w ℓ * (b.index ℓ).toReal + ∑' ℓ, w ℓ * A.B.matrixPrimeDef_8 ℓ a.1 b.1 := by
  have hs := core_arithmetic_eq_lem_15058 ha.word hb.word
  have hsup := CoreArithmeticNs3170.abs_eq_lem_14 ha hb
  have hinf := CoreArithmeticNs3170.convex_measure_prop_lem_8 ha hb
  rw [← (hsup.fin.convex_measure_eq_of_log_prime_lem hw).tsum_add (hinf.fin.convex_measure_eq_of_log_prime_lem hw),
    ← (ha.fin.convex_measure_eq_of_log_prime_lem hw).tsum_add (hb.fin.convex_measure_eq_of_log_prime_lem hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.convex_measure_eq_of_log_prime_lem hw).add (hb.fin.convex_measure_eq_of_log_prime_lem hw)).tsum_add (hs.convex_measure_eq_of_log_prime_lem hw))
  rw [← mul_add, ← ENNReal.toReal_add (hsup.fin.core_arithmetic_exists_lem_6 ℓ) (hinf.fin.core_arithmetic_exists_lem_6 ℓ),
    core_arithmetic_eq_of_prime_lem_70 ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).core_arithmetic_exists_lem_6 ℓ) (hs.core_arithmetic_exists_lem_6 ℓ),
    ENNReal.toReal_add (ha.fin.core_arithmetic_exists_lem_6 ℓ) (hb.fin.core_arithmetic_exists_lem_6 ℓ), mul_add, mul_add]
  rfl

end CoreArithmeticNs710

open CoreArithmeticNs710 in
theorem core_arithmetic_eq_lem_13796 : CoreArithmeticNs710 := fun _ =>
  ⟨fun _ h => prime_eq_lem_234 h, fun _ _ ha hb =>
    ⟨CoreArithmeticNs3170.abs_eq_lem_14 ha hb, CoreArithmeticNs3170.convex_measure_prop_lem_8 ha hb, fun _ _ hw => sum_eq_of_log_prime_lem ha hb hw⟩⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs1126
