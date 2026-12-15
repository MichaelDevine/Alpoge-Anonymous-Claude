module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114
import Proofs.MatrixLinear.PolynomialRingsNs260DerivEqMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M : ℕ}
theorem polynomial_rings_eq_lem_3010 {f : Frame g M} (hf : combinatoricsGraphDef_520 M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => wittSubspaceDef_198 (g := g) M (f i) := by
  classical
  have h_step_hyp_5298 : Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrixDetDerivDef (fun s => matrixSumMatrixDef_10 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [combinatoricsGraphDef_520, cardDef_72, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (absDef_104 g : Set (matrixDef_596 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_matrix_abs_prop_lem hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => matrixSumMatrixDef_10 (g := g) M (f s) :=
    (Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.matrix_linear_prop_lem_2394 hconv.isPreconnected h_step_hyp_5298).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))
    (IsFractionRing.injective (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g))

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
