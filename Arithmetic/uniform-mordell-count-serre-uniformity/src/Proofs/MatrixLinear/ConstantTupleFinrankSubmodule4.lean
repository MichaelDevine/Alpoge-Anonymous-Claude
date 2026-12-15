import Proofs.MatrixLinear.ConstantTupleConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def finrankSubmoduleDef_4 (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : ℝ :=
  ((Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_12 p dep N y x') : ℝ) -
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (submoduleAbsDef_12 p dep N y x ⊓ submoduleAbsDef_12 p dep N y x' : Submodule _ _)) /
    Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N)
end

def SchemesCurvesNs34 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)),
  x.eval (submoduleAbsDef_8 p dep N y) = (submoduleAbsDef_12 p dep N y x).dualAnnihilator ∧
  IsConvexMeasureLePred102 p dep N y x x' = finrankSubmoduleDef_4 p dep N y x x' ∧
  0 ≤ IsConvexMeasureLePred102 p dep N y x x' ∧ IsConvexMeasureLePred102 p dep N y x x' ≤ 1 ∧
  (submoduleAbsDef_12 p dep N y x' ≤ submoduleAbsDef_12 p dep N y x → IsConvexMeasureLePred102 p dep N y x x' = 0) ∧
  IsConvexMeasureLePred102 p dep N y x x'' ≤ IsConvexMeasureLePred102 p dep N y x x' + IsConvexMeasureLePred102 p dep N y x' x'' ∧
  IsConvexMeasureLePred102 p dep N y x (x' ⊓ x'') ≤ IsConvexMeasureLePred102 p dep N y x x' + IsConvexMeasureLePred102 p dep N y x x'' ∧
  IsConvexMeasureLePred102 p dep N y (x ⊔ x') x'' ≤ IsConvexMeasureLePred102 p dep N y x x'' + IsConvexMeasureLePred102 p dep N y x' x''

def FinrankPrimeStruct20 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep),
  ev (MatrixLinearNs370.AlgClosureLoc6 p) dep (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N), ∃ h : F * G ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N,
      (⟨F * G, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p dep N y x') →
  (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N)) : ℝ) /
      Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ≤
    IsConvexMeasureLePred102 p dep N y (.atom (.t v Finset.univ θ)) x'

end Arithmetic2.ConstantTuple
