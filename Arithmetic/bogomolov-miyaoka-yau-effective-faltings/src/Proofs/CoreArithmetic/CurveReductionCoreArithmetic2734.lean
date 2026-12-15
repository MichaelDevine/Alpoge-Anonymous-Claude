module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart7
public import Proofs.CombinatoricsGraph.CurveReductionSumMem1760
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic1280

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : CoreArithmeticNs3170 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.CoreArithmeticNs10 J e)
  (hE : X.PolynomialRingsNs2092 e la E)
include hG hg hgb hd hc he hE

theorem PolynomialRingsNs2092.core_arithmetic_prop_lem_2734 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c' + 1)) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 100] b)
      (matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la')) / matrixLinearDef_196 X.F X.x (artinGaloisDef_278 (artinGaloisDef_1340 e la))) := by
  have h_step_hyp_53932 := hG.up (hE.matrix_linear_le_lem_862 hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.artin_galois_eq_lem_3658.core_arithmetic_prop_lem_1566 hG h_step_hyp_53932 (matrixLinearDef_196 X.F X.x)
    (hE.matrix_linear_prop_lem_1938 hG hg hgb hd hc he hc' la')

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
