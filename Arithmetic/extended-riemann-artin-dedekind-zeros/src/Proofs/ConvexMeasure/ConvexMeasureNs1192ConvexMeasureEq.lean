module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem convex_measure_eq_lem_3118 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {ξ : MatrixZmodStruct10 W (m + 1)}
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ) {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 1 = ξ (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)) (matrixDef_820 r (1 : WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) c) := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω := by
    have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
    have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
        fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω := by
      funext ω l
      rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
    rwa [e] at h
  have matrix_linear_exists_lem_288 : ∀ (α : Fin (r + 1)) (ω : towerBound),
      sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1))) (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω) α =
        ∑ β, ((matrixDef_820 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (β : ℕ) : IsSubmoduleIffPred42 p m) ω := by
    intro α ω
    simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  have hE := MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 ((1 : ℤ) : ZMod (p ^ (m + 1)))
  have h_exp_le_hyp_114 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) =>
      ∑ β, ((matrixDef_820 r (1 : ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (β : ℕ) : IsSubmoduleIffPred42 p m) ω := by
    convert hE using 1
    funext ω α
    exact (matrix_linear_exists_lem_288 α ω).symm
  have hframe : IsFrame (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) := by
    have e : (fun (α l : Fin (r + 1)) => ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) α l).coeff 0) =
        fun α => Pi.basisFun (AlgClosureLoc6 p) (Fin (r + 1)) α := by
      funext α l
      rw [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply]
      by_cases h : α = l
      · subst h
        simp
      · simp [h, Ne.symm h]
    unfold IsFrame
    rw [e]
    exact (Pi.basisFun (AlgClosureLoc6 p) (Fin (r + 1))).linearIndependent
  have h_eq_hyp_8270 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) * (matrixDef_820 r (1 : ℤ)).map (Int.cast : ℤ → WittSubspaceNs46 p) =
      matrixDef_820 r (1 : WittSubspaceNs46 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp [matrixDef_820, Matrix.map_apply]
  have analyticMatrixDef := hξ.2.pull (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m)) (matrixDef_820 r (1 : ℤ))
    (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) (convexMeasureDef_4 (m + 1) c) IsConvexMeasureExistsPred82 h_exp_le_hyp_114 hframe
  unfold zmodZmodDef_46
  rw [convex_measure_eq_of_zmod_lem_262 S hc hU hUI hE,
    ← hξ.2.base (fun (α : Fin (r + 1)) ω => sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1)))
      (fun l : Fin (r + 1) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p m) ω) α) (convexMeasureDef_4 (m + 1) c) hE,
    ← h_eq_hyp_8270]
  refine (congrArg (fun E : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1)) => ξ E 1 (convexMeasureDef_4 (m + 1) c))
    (funext fun α => funext fun ω => matrix_linear_exists_lem_288 α ω)).trans ?_
  convert analyticMatrixDef using 1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
