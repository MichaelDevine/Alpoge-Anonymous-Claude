import Proofs.CoreArithmetic.CountingFieldsDiscrFinrankPrime
import Proofs.WittSubspace.ArtinGaloisNs1054SumEqZero
import Proofs.CoreArithmetic.MatrixLinearNs12NormIff
import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs878
open NumberField Module AbcStatement Polynomial Matrix
open Fintype (card)

def mvpolyPolyMvpolyDef {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def IsWittSubspacePropPred8 {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, mvpolyPolyMvpolyDef μ (a w) ≠ 0) →
    (∀ w, mvpolyPolyMvpolyDef μ (b w) ≠ 0) → Arithmetic2.V.infPlaceFinPlaceDef_4 (mvpolyPolyMvpolyDef μ) (fun I k => f (I k)) a b ≤ V

def PolynomialRingsStruct156 {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def MatrixLinearNs2508 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, mvpolyPolyMvpolyDef ν (b q) ≠ 0) → ∑ᶠ q, Real.log (ExplicitBounds.WittSubspaceNs430.padicNormAbsPrimeDef (some q) (mvpolyPolyMvpolyDef ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def IsExpAbsExistsPred4 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (abs_eq_lem_500 : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → IsWittSubspacePropPred8 f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ abs_eq_lem_500 v = abs_eq_lem_500 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ PolynomialRingsStruct156 M f μ (v - v')

def IsDiscrFinrankLogExistsPred12 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, ExplicitBounds.ArtinGaloisNs1054.IsPrimeDvdPred28 m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, ExplicitBounds.ArtinGaloisNs1054.IsAbelianHeightsLePred m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + ExplicitBounds.MatrixLinearNs2016.wittSubspaceDef_212 (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def MatrixLinearNs2496 : Prop := ExplicitBounds.WittSubspaceNs430.WittSubspaceNs58.IsFinPlaceIdealNormIdealExistsPred2 → ExplicitBounds.WittSubspaceNs430.MatrixLinearNs12.WittSubspaceNs188 → MatrixLinearNs2508 → IsExpAbsExistsPred4

end Arithmetic2.V.WittSubspaceNs878
