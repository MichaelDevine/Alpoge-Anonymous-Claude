module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_lem_316 : IsPolyPrimeEqPred2 := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (wittDef_82 p (CoreArithmeticNs2718 p) x i).coeff 0 = (x i : CoreArithmeticNs2718 p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := CoreArithmeticNs2718 p)) (x i)
  simp only [artin_galois_mem_of_mvpoly_poly_lem_22, IsCoreArithmeticEqPred10, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : CoreArithmeticNs2718 p)) = fun i => (wittDef_82 p (CoreArithmeticNs2718 p) x (IsNormLePred22 i 0).1.1).coeff (IsNormLePred22 i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end Arithmetic2.Roth.WittSubspaceNs1056
