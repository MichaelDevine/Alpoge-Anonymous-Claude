module
public import Proofs.Finset.FinsetProd7

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

def auxDef_3431 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def auxDef_12883 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  auxDef_3431 T k (Nat.factorial (k + 1)) j + 1

def auxDef_10871 (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def auxDef_8269 (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  auxDef_10871 (auxDef_12883 T) k j

def auxDef_10924 (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def auxDef_8716 (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := auxDef_10924 (auxDef_3431 T) d H j

end aux_sym_5167.AuxNs3164.AuxNs3439
