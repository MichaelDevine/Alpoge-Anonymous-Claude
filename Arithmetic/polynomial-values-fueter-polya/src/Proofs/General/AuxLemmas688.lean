module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs3439

def auxDef_4242 (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def auxDef_3973 (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def auxDef_9972 (b : ℕ) : ℕ := 27 * auxDef_4242 b * b ^ 2 * auxDef_3973 b

def auxDef_5169 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def auxDef_6199 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def auxDef_6490 (b : ℕ) : ℕ := b * ((2 * auxDef_9972 b + auxDef_3973 b + b + 3) * auxDef_5169 b + 2)

def auxDef_5871 (b : ℕ) : ℕ := 2 ^ auxDef_6490 b * b * (auxDef_6490 b + auxDef_3973 b) + auxDef_3973 b

def auxDef_7681 (b : ℕ) : ℕ := 2 ^ auxDef_6490 b + 1

def auxDef_12379 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := aux_sym_10302 b (auxDef_7681 b) * (4 * auxDef_5871 b + 1)

def auxDef_874 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := auxDef_5871 b + auxDef_12379 aux_sym_10302 b

def auxDef_6341 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  auxDef_874 aux_sym_10302 b + 2 ^ (auxDef_6490 b + 1) + auxDef_9972 b + 4 * auxDef_5871 b + b + 2 * auxDef_5169 b + 1

def auxDef_7885 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * auxDef_874 aux_sym_10302 b + 1) ^ b

def auxDef_5667 (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def auxDef_12576 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + auxDef_7681 b + 4 * auxDef_5871 b + auxDef_6341 aux_sym_10302 b + (4 * b + 2 + 3 * auxDef_7885 aux_sym_10302 b) +
    auxDef_5667 b (auxDef_874 aux_sym_10302 b) (auxDef_6490 b) (auxDef_9972 b) (auxDef_5871 b)

def auxDef_7229 (aux_sym_10302 : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  auxDef_12576 aux_sym_10302 b + auxDef_6199 b + 2 * auxDef_874 aux_sym_10302 b + 2 * (auxDef_9972 b + auxDef_5871 b + auxDef_874 aux_sym_10302 b * b ^ 2) + 1

end aux_sym_5167.aux_sym_10678.AuxNs3439
