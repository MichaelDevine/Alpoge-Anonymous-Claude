import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrimePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittMvpolyDef_16 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)

def IsWittMvpolyPolyLePred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : CoreArithmeticNs16 K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (wittMvpolyDef_16 p n K dep Ξ) R) =
      ev K dep (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def IsWittMvpolyPolyLePred54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : CoreArithmeticNs16 K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ IsSubmoduleAbsLePred p dep K 1 N →
    ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈ IsSubmoduleAbsLePred p (fun _ : Fin d => n) K 1 (e₀ * N)

def IsWittMvpolyPolyLePred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : CoreArithmeticNs16 K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleDef_36 dep K (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈ submoduleDef_36 (fun _ : Fin d => n) K y 1 θ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
