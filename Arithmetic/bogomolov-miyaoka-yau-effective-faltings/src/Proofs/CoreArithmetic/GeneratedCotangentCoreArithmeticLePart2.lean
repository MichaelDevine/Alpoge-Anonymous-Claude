module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

namespace EffectiveForm

def IsCoreArithmeticLePred352 (m : ℕ) : ℕ := (m + 2) ^ ((m + 2) ^ (m + 2))

theorem core_arithmetic_le_lem_474 (m : ℕ) : m ≤ IsCoreArithmeticLePred352 m :=
  calc m ≤ m + 2 := by omega
    _ ≤ (m + 2) ^ ((m + 2) ^ (m + 2)) := Nat.le_self_pow (pow_pos (by omega) _).ne' _

def coreArithmeticDef_2228 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (G (IsCoreArithmeticLePred352 m)))

def coreArithmeticDef_938 (G : ℕ → ℕ) (m : ℕ) : ℕ := 8 * (m + 1) ^ 3 * (coreArithmeticDef_2228 G m + 1)

def coreArithmeticDef_1032 (G : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (m d : ℕ) : ℕ :=
  4 * (m + 1) ^ 3 * (coreArithmeticDef_2228 G m + 1) * (C (coreArithmeticDef_938 G m) d + (coreArithmeticDef_2228 G m + m + 2) ^ 2 * (d + 1))

def polynomialRingsDef_1238 (g : ℕ) : ℕ := (g + 2) ^ 2

def coreArithmeticDef_1224 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (coreArithmeticDef_938 G m) + G (max (IsCoreArithmeticLePred352 m) (G (IsCoreArithmeticLePred352 m)))

end EffectiveForm

end Corollaries.GeneratedCotangent
