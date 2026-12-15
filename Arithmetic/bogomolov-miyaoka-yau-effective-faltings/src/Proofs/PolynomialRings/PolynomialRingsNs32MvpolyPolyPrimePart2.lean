import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodule

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

def IsMvpolyPolyPrimeLePred12 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittSubspaceNs46 p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
          (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittSubspaceNs46 p)) (Ξ l)) (wittSubspaceDef_564 T) (θ' + θ)) →
      ∀ z : Fin d → WittSubspaceNs46 p,
        Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p) (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval z (Ξ l)) (wittSubspaceDef_564 T) θ'

abbrev WittSubspaceNs738 : Prop := IsMvpolyPolyPrimeLePred12 mvpolyPolyDef_666

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
