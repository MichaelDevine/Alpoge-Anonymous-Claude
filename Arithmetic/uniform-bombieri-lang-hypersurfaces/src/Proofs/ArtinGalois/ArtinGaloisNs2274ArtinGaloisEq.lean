import Proofs.MatrixLinear.UniformBoundsDerivDvd
import Proofs.PolynomialRings.ArtinGaloisNs2274MatrixLinearEq

set_option autoImplicit false
namespace UniformBounds.ArtinGaloisNs2274
open IntermediateField

theorem artin_galois_eq_lem_112 : UniformBounds.IsMatrixLinearEqPred628 := by
  classical
  intro matrixLinearDef_1116 sub down wp ad k Ω R _ _ _ _ _ _ _ _
  have h : PolynomialRingsStruct454 fun k K _ _ _ => GT.GeneralType k K := ⟨fun _ _ _ _ _ a => a.1, sub, down⟩
  refine polynomial_rings_prop_lem_186 h (fun F _ _ fg => ?_) k Ω R
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) F).injective
  refine polynomial_rings_prop_lem_452 h F fun Ω R _ _ _ _ _ _ polynomial_rings_eq_lem_2166 a b => ?_
  obtain ⟨h_step_hyp_28236, n, t, -, -, -, tb, -⟩ := id a
  obtain ⟨artinGaloisDef_1580, n', y, D, -, -, h_step_hyp_63204, du, -⟩ := id b
  exact ad F (wp F fg) Ω R (Fin n) (Fin n') t y D h_step_hyp_28236 tb
    ⟨artinGaloisDef_1580, h_step_hyp_63204, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ polynomial_rings_eq_lem_2166 b a

end UniformBounds.ArtinGaloisNs2274
