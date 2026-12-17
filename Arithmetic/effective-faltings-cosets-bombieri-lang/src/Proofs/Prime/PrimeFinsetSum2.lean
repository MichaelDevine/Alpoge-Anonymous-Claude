module
public import Proofs.Topology.PrimeTendstoNhds3
public import Proofs.Finset.FinsetProd7

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

def auxDef_6470 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def auxDef_13462 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def auxDef_2569 (k : ℕ) : ℕ := 2 * auxDef_13462 k ^ k + 5 * (1200 * k) ^ k

def primeDef_179 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def auxDef_7945 (z g m : ℕ) : Prop :=
  primeDef_179 z m ∧ primeDef_179 z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ primeDef_179 z (m + i)

def auxDef_7076 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def auxDef_7104 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * auxDef_2569 (a + 2)) * (j + 1) + 1

def finsetSumDef_64 (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * auxDef_6470 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (auxDef_7104 a j + 1),
      auxDef_7076 g (2 * (j + 1) * auxDef_7104 a j ^ (a + 1))

end aux_sym_5167.AuxNs3164.AuxNs3439
