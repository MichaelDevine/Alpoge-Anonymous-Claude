import Proofs.NumberField.NumberFieldPlaceMvpoly23
import Proofs.NumberField.NumberFieldMvpolyPolyLe17

namespace aux_sym_5167.aux_sym_10058
open aux_sym_5167.D

def auxDef_14258 (a N : ℕ) : ℕ := (auxDef_8448 a N 0 + 1) * (64 * (a + N + 2) ^ 8)
def auxDef_10293 (a N : ℕ) : ℕ := 64 * (a + N + 2) ^ 8
def auxDef_13136 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def auxDef_2057 (a N : ℕ) : ℕ := (a + N + 2) ^ 24
def auxDef_9253 (a N : ℕ) : ℕ := auxDef_13136 a N + auxDef_2057 a N
def auxDef_11893 (a N : ℕ) : ℕ := (a + N + 2) ^ 16
def auxDef_11053 (B : ℕ → ℕ) (a N : ℕ) : ℕ := aux_sym_3671 auxDef_14258 auxDef_10293 auxDef_9253 auxDef_11893 B a N

end aux_sym_5167.aux_sym_10058
