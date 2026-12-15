import Proofs.CoreArithmetic.WittSubspaceNs696CoreArithmetic886
import Proofs.MatrixLinear.WittSubspaceNs70FieldArtinGaloisFramesPart2

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Arithmetic2

def submoduleWittMvpolyDef (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (m k : ℕ)
    (ρ : MatrixLinearStruct120 N q d → MvPolynomial (MatrixLinearNs966 N q d) R)
    (τ : MatrixLinearNs966 N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : MatrixLinearNs966 N q d × Fin d => m) :=
  null (ι := MatrixLinearNs966 N q d × Fin d) (κ := MatrixLinearStruct120 N q d × Fin d) (φ := Unit) p (MatrixLinearNs370.AlgClosureLoc6 p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => threeSiteGhzOrWittVar p (fun _ : MatrixLinearNs966 N q d × Fin d => m) (MatrixLinearNs370.AlgClosureLoc6 p) (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, IsPolynomialRingsExistsPred102 p _ _ (X (absDef_234 j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def MatrixLinearNs1086 {N q d : ℕ} (z : MatrixLinearNs966 N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z MatrixLinearNs966.IsSuppAbsLePred) * Algebra.norm ℤ (z MatrixLinearNs966.g) * Algebra.norm ℤ (z MatrixLinearNs966.mvpoly_poly_eq_lem_10) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def IsMatrixCardLePred4 : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (MatrixLinearNs966 N q d) ≤ polynomialRingsDef_150 N q d t u ∧ Fintype.card (MatrixLinearStruct120 N q d) ≤ polynomialRingsDef_150 N q d t u ∧
    d + 1 ≤ polynomialRingsDef_150 N q d t u ∧ coreArithmeticDef_2596 N q t + 1 ≤ polynomialRingsDef_150 N q d t u ∧ (∀ j ≤ d, absDef_432 N q d t u j ≤ polynomialRingsDef_150 N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (val_fld_3768 : Fin d → Fin q)
      (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (x : MatrixLinearStruct120 N q d),
      (mvpolyPolyAbsDef_6 R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_776 N q d t) (matrixLinearDef_1192 N q t) (polynomialRingsDef_772 N q t) x).totalDegree ≤ polynomialRingsDef_150 N q d t u

end ExplicitBounds.WittSubspaceNs696
