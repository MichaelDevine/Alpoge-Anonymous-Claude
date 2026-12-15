import Proofs.CoreArithmetic.CoreArithmeticNs328CardAbsLe
import Proofs.CoreArithmetic.PureShimuraBoundsCoreArithmeticEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs328
open PureShimura

theorem exit (kf : K.IsPolyDiscrFinrankExistsPred2) (matrixDef_726 : ArtinGaloisNs2270.IsCoreArithmeticEqPred1666) (sg : IsMvpolyPolyDerivExistsPred10) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (f : CoreArithmeticNs1898 S) (g : PolynomialRingsNs712 F) (lc : CoreArithmeticNs2858.TensorLiouvilleNs18 F) (i : X.IsCoreArithmeticEqPred1898 F S)
    (e : X.IsArtinGaloisEqPred2012 F S) : MatrixLinearNs1876.IsArtinGaloisEqPred986 (IsCombinatoricsGraphLePred60 F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (core_arithmetic_prop_lem_3472 kf matrixDef_726 sg f g lc D U₀ _ (le_trans (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end PureShimuraBounds.CoreArithmeticNs328
