import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs2379

def AuxNs336 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def aux_decl_293 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def aux_sym_177 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def aux_sym_134 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, aux_sym_177 p m T ^ AuxNs336 p α
def expLogDef_7 (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def AuxNs1240 (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * expLogDef_7 m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def ennrealNnrealSumDef_4 : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → aux_sym_134 p m T ≠ 0 ∧ aux_sym_134 p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (aux_decl_293 p α : ℝ≥0∞) * aux_sym_177 p m T ^ AuxNs336 p α = ENNReal.ofReal μ * aux_sym_134 p m T

def sumDef_218 : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < aux_decl_293 p α then aux_sym_177 p m T ^ AuxNs336 p α else 0) ≤ m * aux_sym_177 p m T ^ g * aux_sym_134 p m T

def ennrealSumDef : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < aux_decl_293 p x.2.2 then aux_sym_177 p m T ^ AuxNs336 p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * expLogDef_7 m D i T) * aux_sym_134 p m T

abbrev auxDef_13443 (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + aux_decl_293 p x.2.1 + aux_decl_293 p x.2.2 ≤ N * p ^ m}
abbrev AuxNs1402 (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + aux_decl_293 p x.2.1 < (D + i) * p ^ m}
abbrev AuxNs6116 (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < aux_decl_293 p x.2.1}

def sumDef_117 : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → AuxNs1240 q m D i N T →
  q * (∑' x : AuxNs1402 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2) +
      ∑' x : AuxNs6116 p m D i, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2)) <
    ∑' x : auxDef_13443 p m N, aux_sym_177 p m T ^ (AuxNs336 p x.1.2.1 + AuxNs336 p x.1.2.2)

def logDef_83 : Prop := ∀ h t : ℕ, 5 ≤ t →
  AuxNs1240 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def auxDef_4608 : Prop := sumDef_218 → ennrealSumDef
def auxDef_3891 : Prop := ennrealNnrealSumDef_4 → ennrealSumDef → sumDef_117

end aux_sym_5167.AuxNs2379
