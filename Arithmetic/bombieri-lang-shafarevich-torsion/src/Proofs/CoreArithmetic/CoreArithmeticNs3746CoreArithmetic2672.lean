module

public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart46
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmeticNe

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PlacedTensorLiouville.CoreArithmeticNs3746
open ConvexMeasureNs2062

variable {A : MatrixLinearNs110} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev coreArithmeticDef_2672 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ U) ((A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U'))).toReal

private theorem convex_measure_le_lem_18 (U : A.M.Sub ι) : (A.pl ℓ).T.ConvexMeasureNs26 (A.IsPolynomialRingsExistsPred102 ℓ U) := (A.prop_fld_224 ℓ U).1

private theorem core_arithmetic_ne_lem_136 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ U) ((A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U')) ≠ ∞ :=
  core_arithmetic_ne_lem_128 (convex_measure_le_lem_18 ℓ U).2.1 hφ _

private theorem core_arithmetic_ne_lem_170 (d : ConvexMeasureNs62 A) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.IsPolynomialRingsExistsPred102 ℓ U') ≠ ∞ := by
  classical
  rw [← MatrixLinearNs110.matrix_eq_of_prime_lem_4]
  exact MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable _ _ (MatrixLinearNs110.convex_measure_eq_lem_7706 h h'))

theorem log_prime_eq_lem_2 (d : ConvexMeasureNs62 A) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.matrixPrimeDef_8 ℓ U U' := by
  classical
  simp only [MatrixLinearNs110.matrix_eq_lem_808]
  exact MatrixLinearNs110.log_prime_eq_of_matrix_lem (d.summable _ _ (MatrixLinearNs110.convex_measure_eq_lem_7706 h h'))

theorem core_arithmetic_le_lem_6172 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : coreArithmeticDef_2672 ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem U U'))
    ((A.primePrimeDef_18 ℓ).convex_measure_le_lem_4302 U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, ConvexMeasureNs826.core_arithmetic_eq_lem_10086] at le

theorem core_arithmetic_le_lem_2130 (hφ : 0 ≤ φ) (U U' h_step_hyp_4496 : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ U h_step_hyp_4496 ≤ coreArithmeticDef_2672 ℓ φ U U' + coreArithmeticDef_2672 ℓ φ U' h_step_hyp_4496 :=
  ENNReal.toReal_le_add (core_arithmetic_le_lem_4988 φ _ _ _) (core_arithmetic_ne_lem_136 ℓ hφ U U') (core_arithmetic_ne_lem_136 ℓ hφ U' h_step_hyp_4496)

private theorem core_arithmetic_le_lem_2270 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem core_arithmetic_le_lem_868 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (V : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ (U ⊔ U') V ≤ coreArithmeticDef_2672 ℓ φ U V + coreArithmeticDef_2672 ℓ φ U' V + A.matrixPrimeDef_8 ℓ U U' :=
  core_arithmetic_le_lem_2270 (core_arithmetic_le_lem_5900 _ _ _ _) (core_arithmetic_ne_lem_136 ℓ hφ U V) (core_arithmetic_ne_lem_136 ℓ hφ U' V) (core_arithmetic_ne_lem_170 ℓ d h h')

theorem core_arithmetic_le_lem_156 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (V : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ V (U ⊓ U') ≤ coreArithmeticDef_2672 ℓ φ V U + coreArithmeticDef_2672 ℓ φ V U' + A.matrixPrimeDef_8 ℓ U U' := by
  refine core_arithmetic_le_lem_2270 ?_ (core_arithmetic_ne_lem_136 ℓ hφ V U) (core_arithmetic_ne_lem_136 ℓ hφ V U') (core_arithmetic_ne_lem_170 ℓ d h h')
  rw [MatrixLinearNs110.matrix_eq_lem_1782]
  refine core_arithmetic_le_lem_1640 (convex_measure_le_lem_18 ℓ U) (convex_measure_le_lem_18 ℓ U') (convex_measure_le_lem_18 ℓ _) ?_ hφ _
  simp only [← MatrixLinearNs110.matrix_eq_lem_1782, (A.prop_fld_224 ℓ _).2, ConvexMeasureNs826.convex_measure_eq_lem_6674]

theorem core_arithmetic_le_lem_3806 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    φ * rel U U' ≤ coreArithmeticDef_2672 ℓ φ U U' + A.matrixPrimeDef_8 ℓ U U' := by
  have le := ENNReal.toReal_le_add (core_arithmetic_le_lem_3184 (convex_measure_le_lem_18 ℓ U') (convex_measure_le_lem_18 ℓ (U ⊔ U')) ((A.IsPolynomialRingsExistsPred102 ℓ).mono le_sup_right) hφ _)
    (core_arithmetic_ne_lem_136 ℓ hφ U U') (core_arithmetic_ne_lem_170 ℓ d h h')
  rwa [(A.prop_fld_224 ℓ _).2, (A.prop_fld_224 ℓ _).2, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← convex_measure_eq_zero_lem_872,
    ENNReal.toReal_ofReal (mul_nonneg hφ (convex_measure_le_lem_3808 U U'))] at le

end PlacedTensorLiouville.CoreArithmeticNs3746
