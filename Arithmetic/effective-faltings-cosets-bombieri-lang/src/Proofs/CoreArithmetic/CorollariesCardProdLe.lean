module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff
public import Proofs.CoreArithmetic.CorollariesCardCoeffAbs

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

theorem card_prod_le_of_coprime_lem {K : ℕ → ℕ → ℕ → ℕ} (hK : IsCoprimeSeparableCoeffNeZeroPred2 K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (naturalRadical (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have coeff_ne_zero_of_val_lem : coeffNatDegSumDef_18 (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [prod_mem_lem_266, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (separable_prod_mem_lem_6 s) (W ^ s.card) n (card_coeff_abs_le_lem hs) a b hcop coeff_ne_zero_of_val_lem
  rw [separable_card_nat_deg_mem_lem, prod_mem_lem_266, hcast, Int.natAbs_natCast] at h
  simpa using h

end Corollaries
