module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

namespace aux_sym_7037

def auxDef_9762 (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem aux_sym_901 (m : ℕ) : m ≤ auxDef_9762 m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def auxDef_10692 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (auxDef_9762 m)))

def aux_sym_3567 (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (auxDef_10692 G m + 1)

def auxDef_4850 (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (auxDef_10692 G m + 1) * (C (aux_sym_3567 G m) d + (auxDef_10692 G m + m + 2) ^ 2 * (d + 1))

def auxDef_14122 (g : ℕ) : ℕ := (g + 2) ^ 2

def auxDef_5892 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (aux_sym_3567 G m) + G (max (auxDef_9762 m) (G (auxDef_9762 m)))

end aux_sym_7037

end AuxNs3019.AuxNs4389
