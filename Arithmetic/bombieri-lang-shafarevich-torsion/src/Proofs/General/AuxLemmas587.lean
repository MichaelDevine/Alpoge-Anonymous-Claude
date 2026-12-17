import Proofs.NumberField.NumberFieldPlaceMvpoly23

namespace aux_sym_5167.AuxNs105.AuxNs5399

def auxDef_4771 (a N : ℕ) : ℕ :=
  N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) + N * (N + 1)

def auxDef_7775 (a N : ℕ) : ℕ := 16 * (N + 1) ^ 2 * (a * N + 1) ^ 2

def auxDef_7027 (a N : ℕ) : ℕ := 16 * (auxDef_4771 a N + 1) * (a * N + N + 2) ^ 4

def auxDef_2599 (a N : ℕ) : ℕ := 1000 * (a * N + 2) ^ 4

def auxDef_13136 (a N : ℕ) : ℕ := 2 * auxDef_7775 a N * (64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 + auxDef_7775 a N + 3)

def auxDef_2057 (a N : ℕ) : ℕ :=
  2 * (4 * a * N ^ 2 + 2) * (auxDef_4771 a N * (a * N + N + a + 6) + 4 * a * N ^ 2 + 3)

def auxDef_11893 (a N : ℕ) : ℕ := 4 * (1 + 4 * a * N ^ 2 + 2 * auxDef_4771 a N * (N + 1))

def auxDef_8872 (a N : ℕ) : ℕ := auxDef_13136 a N + auxDef_2057 a N

def auxDef_11053 (B : ℕ → ℕ) (a N : ℕ) : ℕ :=
  aux_sym_10058.aux_sym_3671 auxDef_7027 auxDef_2599 auxDef_8872 auxDef_11893 B a N

def auxDef_10831 (B : ℕ → ℕ) (a N : ℕ) : ℕ := 9 * auxDef_11053 B a N * (auxDef_11053 B a N).factorial

def auxDef_9339 (B : ℕ → ℕ) (δ : ℕ) : ℕ := aux_sym_10058.aux_sym_10775 (auxDef_11053 B) δ

end aux_sym_5167.AuxNs105.AuxNs5399
