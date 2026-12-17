import Proofs.NumberField.NumberFieldFinrankPrime3
import Proofs.NumberField.NumberFieldPlacePoly39
import Proofs.Topology.PrimeFilterLog
import Proofs.WittVector.WittNumberFieldMvpoly55

section

noncomputable section
namespace aux_sym_5167.V.AuxNs5038
open NumberField Module aux_sym_4157 Polynomial Matrix
open Fintype (card)

def aux_sym_14 {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def auxDef_4412 {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, aux_sym_14 μ (a w) ≠ 0) →
    (∀ w, aux_sym_14 μ (b w) ≠ 0) → aux_sym_5167.V.aux_sym_5267 (aux_sym_14 μ) (fun I k => f (I k)) a b ≤ V

def auxDef_4627 {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def AuxNs5916 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, aux_sym_14 ν (b q) ≠ 0) → ∑ᶠ q, Real.log (aux_sym_4781.AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def expDef_15 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (aux_sym_3630 : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → auxDef_4412 f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ aux_sym_3630 v = aux_sym_3630 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ auxDef_4627 M f μ (v - v')

def intermediateFieldNumberFieldFinrankDef_21 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, aux_sym_4781.AuxNs2405.polyPrimeComplexDef m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, aux_sym_4781.AuxNs2405.aux_decl_161 m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + aux_sym_4781.AuxNs4956.auxDef_2466 (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def AuxNs5893 : Prop := aux_sym_4781.AuxNs2616.AuxNs370.placeIdealDef_3 → aux_sym_4781.AuxNs2616.aux_sym_66.AuxNs1230 → AuxNs5916 → expDef_15

end aux_sym_5167.V.AuxNs5038
