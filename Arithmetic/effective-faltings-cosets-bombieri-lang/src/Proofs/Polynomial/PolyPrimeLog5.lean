module
public import Proofs.General.AuxLemmas1171

@[expose] public section

namespace AuxNs3019.AuxNs6292
open aux_sym_4157

def auxDef_5670 (d M : ℕ) : ℕ := 2 * ((d + 1) * M) ^ (d + 1)

def logDef_50 (K d M : ℕ) : ℕ :=
  auxDef_5670 d M + 3 * 256 ^ d + Nat.log 2 ((K ^ 2 * auxDef_5670 d M ^ 9) ^ d)

def logDef_35 (K j : ℕ) : ℕ :=
  13 + 6 * Nat.log 2 K + (8 * (6 * (j + 1)) ^ (2 ^ (6 * (j + 1)) + 1)) ^ (6 * (j + 1))

def polyCoeffEvalDef_4 (d : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), P.natDegree = d → (∀ i, |P.coeff i| ≤ (M : ℤ)) →
    ∀ (x : ℤ) (n : ℕ), P.eval x = (n.factorial : ℤ) → n ≤ B M ∧ |x| ≤ (M : ℤ) + n.factorial

def primeLogFinsetDef_11 (c : ℕ) : Prop :=
  ∀ a X : ℕ, 2 ≤ a → Nat.log a X ≤ 5 * (((Finset.range (X + 1)).filter
    (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card + c)

def primeDef_126 (c : ℕ) : Prop :=
  ∀ y n : ℕ, c + 10 * y ≤ n → ∃ p : ℕ, p.Prime ∧ y < p ∧ p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n

def primeDef_85 (N : ℕ → ℕ) : Prop :=
  ∀ a j n : ℕ, 2 ≤ a → N j ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - 1 / ((j : ℝ) + 1)) ≤ p

def logDef_90 (K : ℕ → ℕ) : Prop :=
  (∀ e : ℕ, polyCoeffEvalDef_4 (e + 2) (logDef_50 (K (2 * e + 3)) (e + 2))) ∧
    primeLogFinsetDef_11 (84 + 24 * Nat.log 2 (K 23)) ∧
    primeDef_126 (80 + 8 * Nat.log 2 (K 5)) ∧
    primeDef_85 (logDef_35 (K 1))

def logDef_137 : Prop :=
  ∀ n B T : ℕ, 1 ≤ T → n.factorial ≤ B * T ^ n → n ≤ 3 * T + Nat.log 2 B

def polyCoeffEvalDef_10 : Prop :=
  ∀ (P : Polynomial ℤ) (e M : ℕ), P.natDegree = e + 2 → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ, x ≠ 0 →
    |((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2)| ≤
      (auxDef_5670 (e + 2) M : ℤ) * |x| ^ e

def polyCoeffEvalDef_9 : Prop :=
  ∀ (P : Polynomial ℤ) (M : ℕ), 1 ≤ P.natDegree → (∀ i, |P.coeff i| ≤ (M : ℤ)) → ∀ x : ℤ,
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree ∧ |x| ≤ M + |P.eval x|

def auxDef_8131 : Prop :=
  logDef_137 → polyCoeffEvalDef_10 → polyCoeffEvalDef_9 → ∀ e K : ℕ,
    auxDef_2467 (1 / (((2 * e + 3 : ℕ) : ℝ) + 1)) K →
      polyCoeffEvalDef_4 (e + 2) (logDef_50 K (e + 2))

def logDef_152 : Prop :=
  ∀ K : ℕ, auxDef_10695 (1 / (((23 : ℕ) : ℝ) + 1)) K → primeLogFinsetDef_11 (84 + 24 * Nat.log 2 K)

def logDef_18 : Prop :=
  ∀ K : ℕ, auxDef_6373 (1 / (((5 : ℕ) : ℝ) + 1)) K → primeDef_126 (80 + 8 * Nat.log 2 K)

def cardDef_85 : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → n.divisors.card ^ k ≤ k ^ (k * 2 ^ k) * n

def auxDef_2141 : Prop :=
  cardDef_85 → ∀ K : ℕ, auxDef_13173 (1 / (((1 : ℕ) : ℝ) + 1)) K →
    primeDef_85 (logDef_35 K)

theorem aux_lem_15699 (hG : logDef_137) (hD : polyCoeffEvalDef_10) (hV : polyCoeffEvalDef_9)
    (hF : auxDef_8131) (hW : logDef_152) (h_step_14129 : logDef_18)
    (hτ : cardDef_85) (hL : auxDef_2141) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) : logDef_90 K := by
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcf (n : ℕ) : auxDef_2722 (1 / ((n : ℝ) + 1)) (K n) :=
    aux_lem_6669 aux_lem_12870 _ _ (hpos n) (hK n)
  have aux_sym_3753 (n : ℕ) : (1 : ℝ) ≤ K n := by
    rcases Nat.eq_zero_or_pos (K n) with h | h
    · have := hK n 1 1 2 one_pos one_pos (by simp) rfl
      rw [h] at this
      norm_num at this
    · exact_mod_cast h
  exact ⟨fun e => hF hG hD hV e _
      (aux_lem_23905 aux_lem_12870 aux_lem_24204 _ _ (hpos _) (hcf _)),
    hW _ (aux_lem_4657 aux_lem_12870 aux_lem_15405 _ _ (hpos _) (aux_sym_3753 _) (hK _)),
    h_step_14129 _ (aux_lem_11702 aux_lem_12870 aux_lem_18468 _ _ (hpos _) (hcf _)),
    hL hτ _ (aux_lem_25345 aux_lem_12870 _ _ (hpos _) (hcf _))⟩

end AuxNs3019.AuxNs6292
