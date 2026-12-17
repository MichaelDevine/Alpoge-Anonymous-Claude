module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

def aux_decl_688 (d : ℕ) : ℕ := 2 * d * (d + 1)

def aux_decl_637 (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def aux_decl_475 (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def aux_decl_465 (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def aux_decl_523 (d : ℕ) : ℕ := 2 * d + 2

def auxDef_6108 (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

end aux_sym_5167.AuxNs191.AuxNs380
