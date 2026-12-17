import Proofs.MvPolynomial.MvpolyMatrixDet222
import Proofs.MvPolynomial.MvpolyComplexNormEq4

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs399
open MvPolynomial aux_sym_6671
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def AuxNs378 (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := AuxStruct23.aux_decl_458 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def AuxNs149 (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := aux_sym_5258 Y θ b u ∧ (vanishingIdeal ℂ (AuxNs378 Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (AuxNs378 Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ AuxNs378 Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem complex_iff_lem_6 {z} : z ∈ AuxNs378 Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [AuxNs378, AuxStruct23.aux_decl_458, funext_iff]
def AuxNs4361 : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, aux_sym_4729.B.AuxNs473 Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, AuxNs149 Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → AuxNs149 Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, aux_sym_3620.AuxNs781 Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end AuxNs5875.AuxNs399
