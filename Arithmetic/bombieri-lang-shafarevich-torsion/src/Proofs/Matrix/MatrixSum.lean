import Mathlib

namespace AuxNs4304.AuxNs2639

def auxDef_5704 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def auxDef_5032 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + auxDef_5704 D R A.factorial

def auxDef_13322 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  auxDef_5032 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end AuxNs4304.AuxNs2639
