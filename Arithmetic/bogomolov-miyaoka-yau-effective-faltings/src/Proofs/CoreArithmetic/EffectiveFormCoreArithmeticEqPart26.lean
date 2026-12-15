import Proofs.CoreArithmetic.ParshinCoreArithmeticEqPart3
import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic2590
import Proofs.SchemesCurves.EffectiveFormCoreArithmeticEq
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs1978
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNonempty

namespace Arithmetic2.EffectiveForm

open Module NumberField SmoothCurve

theorem core_arithmetic_eq_lem_12384 {A : ℕ → ℕ} (h : SmallModel A) : PolynomialRingsNs1978 A := fun F _ _ C S a two good ha => by
  obtain ⟨z, G, top, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, zero, le, small⟩ := h F C S two good
  refine ⟨z, G, complex_analytic_eq_zero_of_mvpoly_poly_lem_12, ⟨top, complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero, zero, le⟩, le_trans ?_ (polynomial_rings_le_lem_68 S ha ha)⟩
  have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  simp only [AbcStatement.ht, ← Finset.sum_div, CurveReduction.conductorSize] at small
  rw [div_le_iff₀ (by positivity)] at small
  refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
  unfold bound
  ring

theorem computable_eq_lem_60 : Computable fun b => ack 28 (b + 5) :=
  computable₂_ack.comp (Computable.const 28) (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))

end Arithmetic2.EffectiveForm

namespace Arithmetic2.Parshin

open WittSubspaceNs958

theorem core_arithmetic_eq_lem_15984 : PolynomialRingsNs966 ∧ IsIdealNormIdealDiscrExistsPred2 ∧ IsIdealNormIdealDiscrExistsPred4 :=
  EffectiveForm.core_arithmetic_prop_lem_2590.core_arithmetic_eq_lem_226 EffectiveForm.core_arithmetic_eq_lem_14920 scheme_eq_lem_210 change (ConvexMeasureNs34.schemes_curves_eq_lem_2738 convexMeasureDef_638.2.2.1 convexMeasureDef_638.2.2.2.1 convexMeasureDef_638.2.2.2.2) scheme_eq_lem_356
    MatrixLinearNs1334.core_arithmetic_eq_lem_25480 ((EffectiveForm.core_arithmetic_eq_lem_12384 SmoothCurve.core_arithmetic_eq_lem_7546).polynomial_rings_eq_of_computable_lem_12 EffectiveForm.computable_eq_lem_60) _ MatrixLinearNs136.schemes_curves_prop_lem_20.1
    MatrixLinearNs136.schemes_curves_prop_lem_20.2.1

theorem core_arithmetic_eq_lem_226 : PolynomialRingsNs966 := core_arithmetic_eq_lem_15984.1

theorem core_arithmetic_eq_lem_25256 : IsIdealNormIdealDiscrExistsPred2 := core_arithmetic_eq_lem_15984.2.1

theorem core_arithmetic_eq_lem_22170 : IsIdealNormIdealDiscrExistsPred4 := core_arithmetic_eq_lem_15984.2.2

end Arithmetic2.Parshin
