module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def auxDef_6441 {F : Type} [Field F] {n : ℕ} (α : Fin n → F) : Fin (n + 1) → Fin (n + 1) → F :=
  Fin.cons (Pi.single 0 1) fun i => Fin.cons (α i) (-Pi.single i 1)

def ringHomDef_106 {F : Type} [Field F] {n : ℕ} (σ : F →+* ℝ) (α : Fin n → F) (q : ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons q fun i => round ((q : ℝ) * σ (α i))

def numberFieldLinIndepRingHomDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ),
    LinearIndependent F (fun i => auxDef_6441 α (id i)) ∧ aux_sym_7731 (auxDef_6441 α) ≤ logDef_125 α ∧
      ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (auxDef_6441 α (id i) j) *
          (ringHomDef_106 σ α q j : ℂ)‖ = |(q : ℝ)| * ∏ i, auxDef_2491 (q * σ (α i))

def numberFieldFinrankRingHomDef_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ) (q : ℤ), q ≠ 0 →
    aux_sym_7327 (ringHomDef_106 σ α q) ≤ 2 * Real.exp ((Module.finrank ℚ F : ℝ) * aux_sym_9179 α) * |(q : ℝ)|

def numberFieldFinrankLinIndepDef_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 → ∀ i,
      Real.exp (-((Module.finrank ℚ F : ℝ) * (aux_sym_9179 α + Real.log (2 * aux_sym_7327 (ringHomDef_106 σ α q))))) ≤
        auxDef_2491 (q * σ (α i))

def numberFieldFinrankLinIndepDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (α : Fin n → F) (σ : F →+* ℝ),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
    ∀ y : Fin (n + 1) → ℤ, y ≠ 0 → y ⬝ᵥ ringHomDef_106 σ α q = 0 →
      Real.log |(q : ℝ)| ≤ Real.log ((n : ℝ) + 1) + Real.log (aux_sym_7327 y) +
        (Module.finrank ℚ F : ℝ) * (aux_sym_9179 α + Real.log (((n : ℝ) + 1) * aux_sym_7327 y))

def auxDef_7920 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (1 + d) + n * d * (3 + d + ((n + 1) + A (n + 1) (n + 1) d (2 * t + 1) +
    d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1))))

end aux_sym_5167.AuxNs191.AuxNs380
