import Proofs.MatrixLinear.WCoreArithmeticNs134
import Proofs.MatrixLinear.CoreArithmeticNs2152MatrixLinearExists

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.W

theorem CoreArithmeticNs410 : CoreArithmeticNs14 → SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14 → CoreArithmeticNs134 := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, CoreArithmeticNs2152.hom h.cut, fun D hD => ⟨CoreArithmeticNs2152.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => CoreArithmeticNs2152.ideal_prime_iff_lem_14 o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact CoreArithmeticNs2152.matrix_linear_exists_lem_668 h1
  · obtain ⟨e, γ, h1, -⟩ := (o.val_fld_2112 N n 0 0 A I g).1 0 _ (CoreArithmeticNs2152.matrix_linear_prop_lem_1844 h.smooth)
    exact CoreArithmeticNs2152.matrix_linear_exists_lem_668 h1
  · rw [CoreArithmeticNs2152.complexAnalyticDef_6]
    exact h.integral k _
  · exact CoreArithmeticNs2152.matrix_linear_exists_lem_668 (CombinatoricsGraphNs6.matrix_linear_eq_of_ideal_lem_80 ψ I _ (CoreArithmeticNs2152.matrix_linear_prop_lem_1844 h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := CoreArithmeticNs2152.core_arithmetic_nonempty_lem (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact CoreArithmeticNs2152.le hw

end ProjectiveVarieties.W
