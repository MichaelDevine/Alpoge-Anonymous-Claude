import Proofs.NumberField.NumberFieldMvpolyCoeff

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

def aux_sym_1105 (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
def aux_decl_541 (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
def auxDef_4974 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
def aux_sym_10515 (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k)
end aux_sym_5167
