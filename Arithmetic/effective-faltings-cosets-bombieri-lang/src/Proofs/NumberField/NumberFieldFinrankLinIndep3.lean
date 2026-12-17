module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace87

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def numberFieldFinrankRingHomDef_35 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (β : F), β ≠ 0 →
    Real.exp (-((Module.finrank ℚ F : ℝ) * aux_sym_9179 ![β])) ≤ ‖σ β‖

def numberFieldLogSumDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (x : Fin n → ℤ), x ≠ 0 →
    aux_sym_9179 ![∑ i, α i * (x i : F)] ≤ aux_sym_9179 α + Real.log (n * aux_sym_7327 x)

def numberFieldLogSumDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (α : Fin (m + 1) → F) (y x : Fin (m + 1) → ℤ),
    y ≠ 0 → y ⬝ᵥ x = 0 → ∃ (α' : Fin m → F) (x' : Fin m → ℤ),
      ∑ i, α' i * (x' i : F) = ∑ i, α i * (x i : F) ∧ aux_sym_7327 x' ≤ aux_sym_7327 x ∧
        aux_sym_9179 α' ≤ aux_sym_9179 α + Real.log (2 * aux_sym_7327 y)

def auxDef_6719 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin n → F :=
  Fin.cons α fun j => Pi.single j 1

def auxDef_12819 {n : ℕ} (i₀ : Fin n) : Fin n → Fin (n + 1) := fun i => if i = i₀ then 0 else i.succ

def numberFieldLinIndepRingHomDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (i₀ : Fin n), α i₀ ≠ 0 →
    LinearIndependent F (fun i => auxDef_6719 α (auxDef_12819 i₀ i)) ∧ aux_sym_7731 (auxDef_6719 α) = logDef_125 α ∧
      ∀ (σ : F →+* ℂ) (x : Fin n → ℤ),
        ∏ i : Fin n, ‖∑ j : Fin n, σ (auxDef_6719 α (auxDef_12819 i₀ i) j) * (x j : ℂ)‖ ≤
          ‖∑ j, σ (α j) * (x j : ℂ)‖ * aux_sym_7327 x ^ (n - 1)

def numberFieldDef_204 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F), 0 ≤ aux_sym_9179 α ∧ 1 + aux_sym_9179 α ≤ logDef_125 α) ∧
    ∀ (n : ℕ) (x : Fin n → ℤ), x ≠ 0 → 1 ≤ aux_sym_7327 x

def auxDef_7697 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, d, _ => d
  | m + 2, d, t =>
    max (d * (m + 3 + A (m + 2) (m + 3) d t)) (auxDef_7697 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t))

end aux_sym_5167.AuxNs191.AuxNs380
