import Proofs.MvPolynomial.MvpolyPrimeLog8

section

namespace aux_sym_4781.AuxNs6450
open aux_sym_5167 aux_sym_5167.AuxNs191

def auxDef_13050 (S N : ℕ) : ℕ := (N + S + 4) ^ (2 * S + 2)

def auxDef_12712 (n d t : ℕ) : ℕ := auxDef_13050 (2 * (n - 1)) (auxDef_12719 n d t) + auxDef_5366 n d t + 4 * n

def auxDef_325 (n d t : ℕ) : ℕ := 6 * auxDef_12712 n d t + auxDef_12719 n d t + 8 * (d + 2)

def auxDef_10364 (B : ℕ → ℕ) (n d t : ℕ) : ℕ :=
  auxDef_12041 (auxDef_4321 (B (auxDef_325 n d t)) (B (auxDef_325 n d t)) (auxDef_325 n d t)) d

def auxDef_11508 (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, auxDef_1075 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      mvpolyPrimeLogDef_9 n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

end aux_sym_4781.AuxNs6450
