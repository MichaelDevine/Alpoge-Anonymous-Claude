module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticStruct96Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsCoreArithmeticEqPred1486 : Prop := (IsPrimePrimeNePred2 fun X => Nonempty (WittSubspaceStruct68 X)) →
  IsPrimePropPred6 fun S U lam m => Nonempty (CoreArithmeticStruct96 S U lam m)

def IsPrimeZmodEqPred8 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → towerBound → ZMod (p ^ (m + 1))), MatrixLinearNs1134 (fun ω α => Z α ω) →
    ∀ k, convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) = Z k

def IsCoreArithmeticNeZeroPred24 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : CoreArithmeticStruct96 S U lam m) (h h' : SchemesCurvesNs400) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (j : ℕ), v 0 = 0 → v.IsWittSubspaceExistsPred4 → j ≤ m + 1 →
    g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → convex_measure_eq_lem_1760 h' (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) =
      convex_measure_eq_lem_1760 h (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (g.1 (convexMeasureDef_40 l)))) →
    h' • artin_galois_eq_lem_1890 R.hφ (R.Λ.line v j) = h • artin_galois_eq_lem_1890 R.hφ (R.Λ.line (wittSubspaceDef_1040 g v) j)

def CoreArithmeticNs2214 : Prop := IsWittSubspaceNeZeroPred24 → IsCoreArithmeticNeZeroPred24

def MatrixLinearNs296 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → towerBound → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), MatrixLinearNs1134 (fun ω α => Z α ω) →
    MatrixLinearNs1134 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : MatrixLinearNs806 p m, g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 ∧ matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A' β) : IsSubmoduleIffPred42 p m)

def CoreArithmeticNs1738 : Prop := IsPrimePropPred6 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → towerBound → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → MatrixLinearNs1134 (fun ω α => E α ω) →
    (∀ k, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) (k + i) ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) k) →
    S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1) E a

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
