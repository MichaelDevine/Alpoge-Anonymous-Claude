import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920
import Proofs.ConvexMeasure.CoreArithmeticNs2568CoreArithmeticLe

set_option autoImplicit false
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_9136 : IsContIntegrableMeasurableLePred2 := by
  intro n F F' Z _ _ _ _ _ _ _ ν _ φ K f hφ ⟨hK, hf, h0⟩
  have cf : HasCompactSupport f := .intro hK h0
  have := FiniteDimensional.complete ℝ F'
  exact ⟨fun m u hm m0 _ h => CoreArithmeticNs2568.IsCoreArithmeticEqPred2 hφ (g := fun y => ‖f y‖) (u := fun y => ‖u y‖) hf.continuous.norm cf.norm hm m0 (fun _ => norm_nonneg _) h,
    fun c ε hc hε => ⟨⟨hK.cthickening, CoreArithmeticNs2568.matrix_linear_prop_lem_10 hφ hc hf cf, CoreArithmeticNs2568.coreArithmeticDef_100 h0 hε⟩, fun y => (CoreArithmeticNs2568.deriv_sum_eq_of_coeff_lem hφ hc hf cf y).2⟩⟩

end ProjectiveVarieties.CoreArithmeticNs3214
