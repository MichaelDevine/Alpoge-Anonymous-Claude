module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart74

@[expose] public section

namespace Corollaries.CoreArithmeticNs3664
open AbcStatement

def coreArithmeticDef_1174 (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def coreArithmeticDef_1060 (K d M : ℕ) : ℕ :=
  coreArithmeticDef_1174 d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * coreArithmeticDef_1174 d M ^ 9) ^ d)

def coreArithmeticDef_682 (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def IsPolyCoeffNatDegLePred (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def IsPrimeCardNePred (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def IsPrimeExistsPred166 (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def IsPrimeExistsPred104 (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def IsCoreArithmeticEqPred1924 (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, IsPolyCoeffNatDegLePred (e + 2) (coreArithmeticDef_1060 (K (2 * e + 3)) (e + 2))) ∧
    IsPrimeCardNePred (84 + 24 * Nat.log 2 (K 23)) ∧
    IsPrimeExistsPred166 (80 + 8 * Nat.log 2 (K 5)) ∧
    IsPrimeExistsPred104 (coreArithmeticDef_682 (K 1))

def IsCoreArithmeticLePred456 : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def IsPolyCoeffNatDegNeZeroPred2 : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (coreArithmeticDef_1174 (e + 2) M : ℤ) * |x| ^ e

def IsPolyCoeffNatDegLePred2 : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def IsCoreArithmeticEqPred1752 : Prop :=
  IsCoreArithmeticLePred456 → IsPolyCoeffNatDegNeZeroPred2 → IsPolyCoeffNatDegLePred2 → ∀ e K : ℕ,
    IsAbsNeZeroPred12 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      IsPolyCoeffNatDegLePred (e + 2) (coreArithmeticDef_1060 K (e + 2))

def IsCoreArithmeticEqPred3044 : Prop :=
  ∀ K : ℕ, IsPolynomialRingsLePred152 (1 / (((23 : ℕ) : ℝ) + 1)) K → IsPrimeCardNePred (84 + 24 * Nat.log 2 K)

def IsCoreArithmeticEqPred322 : Prop :=
  ∀ K : ℕ, IsPolynomialRingsLePred88 (1 / (((5 : ℕ) : ℝ) + 1)) K → IsPrimeExistsPred166 (80 + 8 * Nat.log 2 K)

def IsCardLePred68 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def IsCoreArithmeticEqPred448 : Prop :=
  IsCardLePred68 → ∀ K : ℕ, IsAbsNeZeroPred72 (1 / (((1 : ℕ) : ℝ) + 1)) K →
    IsPrimeExistsPred104 (coreArithmeticDef_682 K)

theorem core_arithmetic_prop_lem_1838 (hG : IsCoreArithmeticLePred456) (hD : IsPolyCoeffNatDegNeZeroPred2) (hV : IsPolyCoeffNatDegLePred2)
    (hF : IsCoreArithmeticEqPred1752) (hW : IsCoreArithmeticEqPred3044) (h_eq_hyp_2486 : IsCoreArithmeticEqPred322)
    (hτ : IsCardLePred68) (hL : IsCoreArithmeticEqPred448) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : IsCoreArithmeticEqPred1924 K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : IsAbsNeZeroPred16 (1 / ((n : ℝ) + 1)) (K n) :=
    core_arithmetic_eq_lem_5124 core_arithmetic_eq_lem_9956 _ _ (hpos n) (hK n)
  have matrix_linear_le_lem_796 (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (core_arithmetic_eq_lem_18414 core_arithmetic_eq_lem_9956 prod_mem_lem_282 _ _ (hpos _) (hcf _)),
    hW _ (core_arithmetic_eq_lem_3576 core_arithmetic_eq_lem_9956 prod_mem_lem_174 _ _ (hpos _) (matrix_linear_le_lem_796 _) (hK _)),
    h_eq_hyp_2486 _ (core_arithmetic_exists_lem_482 core_arithmetic_eq_lem_9956 core_arithmetic_eq_lem_14252 _ _ (hpos _) (hcf _)),
    hL hτ _ (core_arithmetic_eq_lem_19520 core_arithmetic_eq_lem_9956 _ _ (hpos _) (hcf _))⟩

end Corollaries.CoreArithmeticNs3664
