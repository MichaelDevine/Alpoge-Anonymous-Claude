module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

structure CoreArithmeticStruct96 (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)
  X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))
  φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170
  hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ
  val : ∀ N, MatrixLinearNs1468 N → artin_galois_eq_lem_1890 hφ (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam (Function.Embedding.refl ℕ) N
  Λ : WittSubspaceStruct68 X

def IsCoreArithmeticExistsPred320 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def sumZmodDef_2 {A : Type} [Fintype A] (r : A → WittSubspaceNs46 p) : WittSubspaceAbstractNs p := ∑ k, Finsupp.single (IsCoreArithmeticExistsPred320 A k) (r k)

open Classical in
def matrix_linear_prop_lem_30 {A : Type} [Fintype A] (m : ℕ) (Z : A → towerBound → ZMod (p ^ (m + 1))) : SchemesCurvesNs400 :=
  if h : ∃ g : SchemesCurvesNs400, ∀ k, convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) = Z k then h.choose else 1

def coreArithmeticDef_1760 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) : MatrixZmodStruct10 W (m + 1) :=
  fun {_ _} _ _ Z w a => matrix_linear_prop_lem_30 m Z • MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun α => MatrixLinearNs370.core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (sumZmodDef_2 (w α)) ((j : ℕ) + 1))

def coreArithmeticDef_1490 {S : WittSubspaceNs1120 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : CoreArithmeticStruct96 S U lam m) (h : SchemesCurvesNs400) (a : ℕ) : ConvexMeasureCellNs8 W.M :=
  ConvexMeasureCellNs8.map (R.hφ.comp (W.prop_fld_1460 h)) (R.X.matrixLinearDef_216 a)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
