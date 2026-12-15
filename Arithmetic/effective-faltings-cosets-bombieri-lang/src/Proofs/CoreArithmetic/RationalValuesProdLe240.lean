module
public import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.Subspace2ExpLePred28
public import Proofs.WittSubspace.Subspace2WittSubspaceIff
public import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart3

@[expose] public section

namespace Arithmetic2.Deduction.RationalValues
open Arithmetic2.Roth.Subspace2

theorem prod_le_lem_240 (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem exp_abs_le_of_sum_lem {A : ℕ → ℕ → ℕ → ℕ} (hA : IsWittSubspaceLePred118 A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (h_eq_hyp_8556 : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := exp_prop_lem_18 hA prod_ne_zero_lem_28 core_arithmetic_eq_lem_9602
    n 0 hn x hsum hg h_eq_hyp_8556 i
  have hR : ((AbcStatement.naturalRadical (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem core_arithmetic_le_lem_5004 {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem witt_subspace_le_lem_896 : WittSubspaceNs90 := by
  intro A hA r x hr hsum h_eq_hyp_8556 hg i
  have hρ := prod_le_lem_240 (∏ j, x j).natAbs
  have val_fld_1540 : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have val_fld_1626 : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (exp_abs_le_of_sum_lem hA 2 le_rfl x hsum h_eq_hyp_8556 hg i).trans
      (core_arithmetic_le_lem_5004 val_fld_1540 (Real.exp_pos _).le hρ (by decide))
  · exact (exp_abs_le_of_sum_lem hA 3 (by norm_num) x hsum h_eq_hyp_8556 hg i).trans
      (core_arithmetic_le_lem_5004 val_fld_1626 (Real.exp_pos _).le hρ (by decide))

end Arithmetic2.Deduction.RationalValues
