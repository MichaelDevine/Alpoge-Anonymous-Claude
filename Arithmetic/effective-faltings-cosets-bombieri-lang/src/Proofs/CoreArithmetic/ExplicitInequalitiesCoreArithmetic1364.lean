module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844TendstoExistsPred10
public import Proofs.CoreArithmetic.ExplicitInequalitiesProdLePred26

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

def coreArithmeticDef_1364 (c : ℕ → ℕ → ℕ) (k : ℕ) : ℕ := (4 ^ (60 * k) * c (60 * k) 1) ^ 2 + 1

def coreArithmeticDef_2780 (k : ℕ) : ℕ := (60 * k) ^ 2 + 100

def coreArithmeticDef_566 (k : ℕ) : ℕ := 2 * coreArithmeticDef_2780 k ^ k + 5 * (1200 * k) ^ k

def IsPrimeLePred120 (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def IsCoreArithmeticLePred280 (z g m : ℕ) : Prop :=
  IsPrimeLePred120 z m ∧ IsPrimeLePred120 z (m + g) ∧
    ∀ i : ℕ, 1 ≤ i → i < g → ¬ IsPrimeLePred120 z (m + i)

def coreArithmeticDef_1486 (g j : ℕ) : ℕ :=
  128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g +
    8 * (j + 1) * Nat.factorial (8 * (g + 1) * (j + 1) + 1) ^ 2

def coreArithmeticDef_1494 (a j : ℕ) : ℕ := 8 * 2 ^ (a + 3) * (2 * coreArithmeticDef_566 (a + 2)) * (j + 1) + 1

def sumDef_286 (c : ℕ → ℕ → ℕ) (a j : ℕ) : ℕ :=
  8 * (j + 1) * coreArithmeticDef_1364 c (a + 2) ^ (a + 1) +
    ∑ g ∈ Finset.range (coreArithmeticDef_1494 a j + 1),
      coreArithmeticDef_1486 g (2 * (j + 1) * coreArithmeticDef_1494 a j ^ (a + 1))

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
