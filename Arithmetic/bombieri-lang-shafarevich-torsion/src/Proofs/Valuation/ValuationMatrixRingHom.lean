import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix
variable {g : ℕ}

abbrev AuxStruct24 (g : ℕ) := aux_sym_6975 g → ℤ
def aux_sym_251 (a b : AuxStruct24 g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def aux_sym_106 (m : aux_sym_6975 g → Fin 2) : AuxStruct24 g := fun i => ((m i : ℕ) : ℤ)
def aux_sym_178 (n : AuxStruct24 g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure aux_sym_10109 {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxStruct24 g → F) : Prop where
  z0 : ζ 0 = 1
  aux_sym_7340 : ∀ a b, ζ (a + b) = ζ a * ζ b
  fld_1435 : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  aux_sym_5201 : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * aux_sym_178 n + 2 * h * aux_sym_251 n a) * u a
  aux_sym_4782 : ∃ s : (aux_sym_6975 g → Fin 2) → ℤ, ∀ a b c d y : AuxStruct24 g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : aux_sym_6975 g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * aux_sym_251 y (aux_sym_106 m)) *
      (u (a + y + h • aux_sym_106 m) * u (b + y + h • aux_sym_106 m) * u (c + y + h • aux_sym_106 m) * u (d + y + h • aux_sym_106 m))
def aux_sym_1148 {F : Type} [CommRing F] (h : ℤ) (u : AuxStruct24 g → F) : Prop := ∀ a, ∃ m : AuxStruct24 g, u (a + h • m) ≠ 0
def AuxNs369 {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def aux_sym_10798 (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def aux_sym_3191 (h : ℕ) (τ : aux_sym_3628 g) (a : AuxStruct24 g) : ℂ := aux_sym_5344 τ fun i => (a i : ℚ) / (2 * h)
def auxDef_11178 : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ aux_sym_5808 g, aux_sym_10109 h (aux_sym_10798 h) (aux_sym_3191 h τ) ∧ aux_sym_1148 h (aux_sym_3191 h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : AuxStruct24 g → F) (a : AuxStruct24 g) : Prop := ∀ m : AuxStruct24 g, v (u (a + h • m)) ≤ v (u a)
def aux_sym_8606 (v : Valuation F Γ) (l : ℤ) (u : AuxStruct24 g → F) : Prop :=
  ∀ c : AuxStruct24 g, v (u (l • c)) ≤ 1 ∧ ∃ m : AuxStruct24 g, v (u (l • c + (2 * l) • m)) = 1
def auxDef_11916 (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end aux_sym_9078.aux_sym_6091
