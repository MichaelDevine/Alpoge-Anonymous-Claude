module
public import Proofs.Prime.PrimeFinsetSum2

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

def AuxNs6486 : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) → ∀ N : ℕ,
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) - ({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q * N| ≤
      2 * q

def auxDef_8196 : Prop :=
  ∀ z g m : ℕ, auxDef_7945 z g (m + z.factorial ^ 2) ↔ auxDef_7945 z g m

def sqrtDef_3 : Prop :=
  ∀ z g N : ℕ, 1 ≤ z → 1 ≤ g →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ auxDef_7945 z g m}.ncard : ℝ)| ≤
      ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def AuxNs1416 : Prop := AuxNs6030 → AuxNs3490 → sqrtDef_3

def auxDef_7787 : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∀ j N N' : ℕ, auxDef_7076 g j ≤ N → auxDef_7076 g j ≤ N' →
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) / N -
        ({m : ℕ | 1 ≤ m ∧ m ≤ N' ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) / N'| ≤
      1 / ((j : ℝ) + 1)

def AuxNs2169 : Prop :=
  AuxNs6486 → auxDef_8196 → sqrtDef_3 → auxDef_7787

end aux_sym_5167.AuxNs3164.AuxNs3439
