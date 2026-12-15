import Proofs.WittSubspace.RationalValuesWittSubspaceEq
import Proofs.CombinatoricsGraph.Subspace2ExpLePred28
import Proofs.CoreArithmetic.Subspace2CoreArithmeticEqPart3
import Proofs.WittSubspace.Subspace2WittSubspaceIff
import Proofs.CombinatoricsGraph.Subspace2CombinatoricsGraph214

namespace Arithmetic2.Deduction.RationalValues
open Arithmetic2.Roth.Subspace2 Arithmetic2.E.CoreArithmeticNs3956

def InjectiveFrom (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem combinatorics_graph_exists_lem_320 {A : ℕ → ℕ → ℕ → ℕ} (hA : IsWittSubspaceLePred118 A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : CoreArithmeticNs2126 B := by
  intro r x hr hsum h_eq_hyp_8556 hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := exp_prop_lem_18 hA prod_ne_zero_lem_28 core_arithmetic_eq_lem_9602
    n 0 two x hsum hg h_eq_hyp_8556 i
  have hR : ((AbcStatement.naturalRadical (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem combinatorics_graph_le_lem_1208 {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem deriv_eq_of_mvpoly_poly_lem_34 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = AbcStatement.tower h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, AbcStatement.tower]

theorem combinatorics_graph_exists_lem_366 (z : ℕ) (hz : 421 ≤ z) : InjectiveFrom z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine witt_subspace_exists_lem_98 (2 ^ 2 ^ AbcStatement.tower 4 (y + 400)) (combinatorics_graph_exists_lem_320 (core_arithmetic_prop_lem_3848 combinatorics_graph_prop_lem_934
    witt_subspace_ne_zero_lem_250 witt_subspace_eq_lem_112 witt_subspace_eq_lem_2378 discr_log_eq_lem)
      fun m hm => ExplicitConstantsForm.combinatorics_graph_prop_lem_1064 (by omega) (by omega) (by omega)) n odd ?_
  rw [deriv_eq_of_mvpoly_poly_lem_34, AbcStatement.tower, AbcStatement.tower] at le
  exact (combinatorics_graph_le_lem_1208 (le_trans (by omega) (core_arithmetic_le_lem_5170 4 (y + 400))) (abs_le_lem_2044 4 (y + 400) 1)).trans_le le

theorem combinatorics_graph_eq_lem_5638 : InjectiveFrom 421 := combinatorics_graph_exists_lem_366 421 le_rfl

end Arithmetic2.Deduction.RationalValues
