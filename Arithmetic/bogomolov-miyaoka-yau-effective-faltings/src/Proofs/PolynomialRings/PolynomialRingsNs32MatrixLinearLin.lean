import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodule

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def MatrixLinearLinNs2 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (x x' x'' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)),
  x.eval (submoduleAbsDef_4 p dep N y) = (submoduleAbsDef_22 p dep N y x).dualAnnihilator ∧
  finrankDef_26 p dep N y x x' = finrankSubmoduleDef_10 p dep N y x x' ∧
  0 ≤ finrankDef_26 p dep N y x x' ∧ finrankDef_26 p dep N y x x' ≤ 1 ∧
  (submoduleAbsDef_22 p dep N y x' ≤ submoduleAbsDef_22 p dep N y x → finrankDef_26 p dep N y x x' = 0) ∧
  finrankDef_26 p dep N y x x'' ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x' x'' ∧
  finrankDef_26 p dep N y x (x' ⊓ x'') ≤ finrankDef_26 p dep N y x x' + finrankDef_26 p dep N y x x'' ∧
  finrankDef_26 p dep N y (x ⊔ x') x'' ≤ finrankDef_26 p dep N y x x'' + finrankDef_26 p dep N y x' x''

def MatrixLinearNs2278 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittSubspaceNs46 p) (v : V) (θ : ℝ) (x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) (F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep),
  ev (MatrixLinearNs370.AlgClosureLoc6 p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N), ∃ h : F * G ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N,
      (⟨F * G, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_22 p dep N y x') →
  (Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (IsSubmoduleAbsLtPred2 p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 (θ * N)) : ℝ) /
      Module.finrank (MatrixLinearNs370.AlgClosureLoc6 p) (SubmoduleStruct50 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ≤
    finrankDef_26 p dep N y (.atom (.t v Finset.univ θ)) x'

def PolynomialRingsNs1518 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → WittSubspaceNs46 p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) y (wittSubspaceDef_564 T) θ ≤ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) y' (wittSubspaceDef_564 T') θ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
