module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.CoreArithmetic.WittSubspaceNs702MatrixLinearNs892Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def coreArithmeticDef_270 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (a : ℕ) :
    ConvexMeasureCellNs8 W.M :=
  ConvexMeasureCellNs8.map (R.hφ.comp (W.prop_fld_1460 h)) (ConvexMeasureCellNs8.map (R.X.act.convex_measure_eq_lem_6806 g) (R.X.matrixLinearDef_216 a))

def MatrixLinearNs1532 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ (m + 1))) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (l : A),
    MatrixLinearNs1134 (fun ω α => Z α ω) → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ k, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k) →
    ∀ a, (coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).WittSubspacePointsNs4 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) Z a)

def WittSubspaceLatticeNs : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ (m + 1))) (h : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (l : A),
    MatrixLinearNs1134 (fun ω α => Z α ω) → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ k, convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittSubspaceNs46 p)) a (t : (AlgClosureLoc6 p)ˣ), IsFrame w →
      IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((coreArithmeticDef_270 R h g (IsCoreArithmeticExistsPred320 A l)).tor p D (wittSubspaceDef_788 D t)) • coreArithmeticDef_1760 R Z w a)
        (coreArithmeticDef_1760 R Z (wittTeichmullerMatrixDef_2 l t w) a)

def MatrixLinearNs894 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs1532 → WittSubspaceLatticeNs → MatrixLinearNs892 → IsMatrixPrimeZmodEqPred →
  IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → towerBound → ZMod (p ^ (m + 1))),
    MatrixLinearNs1134 (fun ω α => Z α ω) → MatrixLinearNs1134 (fun ω α => Z' α ω) → ∃ V : B → towerBound → ZMod (p ^ (m + 1)),
      MatrixLinearNs1134 (fun ω α => Sum.elim Z V α ω) ∧ MatrixLinearNs1134 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Z V) (.inr b) N ∧
        IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R) (Sum.elim Z' V) (.inr b) N

def MatrixLinearNs302 : Prop := IsPrimeZmodEqPred8 → IsCoreArithmeticNeZeroPred24 → MatrixLinearNs1532 → WittSubspaceLatticeNs → MatrixLinearNs892 → IsMatrixPrimeZmodEqPred →
  IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m => ∀ R : CoreArithmeticStruct96 S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) (coreArithmeticDef_1760 R)
        (Function.update (fun k => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) l (polynomial_rings_iff_lem_218 ι (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m))) l N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (∑ k, c k • convexMeasureDef_40 (i k) : IsSubmoduleIffPred42 p m)) ∧
      N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) (i l))

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
