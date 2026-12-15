module
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3746CoreArithmeticNePart2

@[expose] public section

open scoped ENNReal

noncomputable section

namespace PlacedTensorLiouville.CoreArithmeticNs3746
open ConvexMeasureNs2062 Closed2 ConvexMeasureNs56

variable {A : MatrixLinearNs110} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev coreArithmeticDef_2672 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ U) ((A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U'))).toReal

variable {ℓ} in
private theorem core_arithmetic_ne_lem_136 (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ U) ((A.pl ℓ).T.coreArithmeticDef_804 φ (A.IsPolynomialRingsExistsPred102 ℓ U')) ≠ ∞ :=
  core_arithmetic_ne_lem_128 (A.prop_fld_224 ℓ U).1.2.1 hφ _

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
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * ConvexMeasureNs826.matrixLinearDef_900 V := fun V => mul_nonneg hφ (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 V)
  have e := congrArg ENNReal.toReal
    (convex_measure_eq_lem_1932 ((A.IsPolynomialRingsExistsPred102 ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [convex_measure_eq_lem_1364 (A.prop_fld_224 ℓ _).1 hφ, convex_measure_eq_lem_3168 (A.prop_fld_224 ℓ _).1 hφ,
    (A.prop_fld_224 ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (core_arithmetic_ne_lem_136 (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : coreArithmeticDef_2672 ℓ φ U U' ≤ coreArithmeticDef_2672 ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (core_arithmetic_ne_lem_136 hφ)
    ((A.pl ℓ).T.convex_measure_le_lem_3936 _ (sup_le_sup_right ((A.IsPolynomialRingsExistsPred102 ℓ).mono inf_le_right) _))
  show _ ≤ φ * (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ U'))
  linarith

theorem core_arithmetic_le_lem_2130 (hφ : 0 ≤ φ) (U U' h_step_hyp_4496 : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ U h_step_hyp_4496 ≤ coreArithmeticDef_2672 ℓ φ U U' + coreArithmeticDef_2672 ℓ φ U' h_step_hyp_4496 :=
  ENNReal.toReal_le_add (core_arithmetic_le_lem_4988 φ _ _ _) (core_arithmetic_ne_lem_136 hφ) (core_arithmetic_ne_lem_136 hφ)

private theorem core_arithmetic_le_lem_2270 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem core_arithmetic_le_lem_868 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (V : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ (U ⊔ U') V ≤ coreArithmeticDef_2672 ℓ φ U V + coreArithmeticDef_2672 ℓ φ U' V + A.matrixPrimeDef_8 ℓ U U' :=
  core_arithmetic_le_lem_2270 (core_arithmetic_le_lem_5900 _ _ _ _) (core_arithmetic_ne_lem_136 hφ) (core_arithmetic_ne_lem_136 hφ)
    (core_arithmetic_ne_lem_170 ℓ d h h')

theorem core_arithmetic_le_lem_156 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') (V : A.M.Sub ι) :
    coreArithmeticDef_2672 ℓ φ V (U ⊓ U') ≤ coreArithmeticDef_2672 ℓ φ V U + coreArithmeticDef_2672 ℓ φ V U' + A.matrixPrimeDef_8 ℓ U U' := by
  have key := core_arithmetic_le_lem_1640 (A.prop_fld_224 ℓ U).1 (A.prop_fld_224 ℓ U').1 (A.prop_fld_224 ℓ (U ⊔ U')).1
    (by simp only [← MatrixLinearNs110.matrix_eq_lem_1782, (A.prop_fld_224 ℓ _).2, ConvexMeasureNs826.convex_measure_eq_lem_6674]) hφ (A.IsPolynomialRingsExistsPred102 ℓ V)
  rw [← MatrixLinearNs110.matrix_eq_lem_1782] at key
  exact core_arithmetic_le_lem_2270 key (core_arithmetic_ne_lem_136 hφ) (core_arithmetic_ne_lem_136 hφ) (core_arithmetic_ne_lem_170 ℓ d h h')

theorem core_arithmetic_le_lem_3806 (d : ConvexMeasureNs62 A) (hφ : 0 ≤ φ) (h : A.ConvexMeasureNs104 U) (h' : A.ConvexMeasureNs104 U') :
    φ * rel U U' ≤ coreArithmeticDef_2672 ℓ φ U U' + A.matrixPrimeDef_8 ℓ U U' := by
  have key := core_arithmetic_le_lem_3184 (A.prop_fld_224 ℓ U').1 (A.prop_fld_224 ℓ (U ⊔ U')).1 ((A.IsPolynomialRingsExistsPred102 ℓ).mono le_sup_right)
    hφ (A.IsPolynomialRingsExistsPred102 ℓ U)
  simp only [(A.prop_fld_224 ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨core_arithmetic_ne_lem_136 hφ, core_arithmetic_ne_lem_170 ℓ d h h'⟩)] at key
  show φ * (ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * ConvexMeasureNs826.convex_measure_eq_lem_6674 U U')).trans
    (key.trans ENNReal.toReal_add_le)

end PlacedTensorLiouville.CoreArithmeticNs3746
