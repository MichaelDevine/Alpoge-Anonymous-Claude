import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace aux_sym_4781
open MvPolynomial

variable {σ : Type}

def mvpolyCoeffSumDef_18 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem mvpoly_sum_le_lem_13 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem coeff_sum_eq_of_mvpoly_lem_52 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyCoeffSumDef_18 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_52 support_add, coeff_sum_eq_of_mvpoly_lem_52 Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_52 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem eq_of_mvpoly_lem_133 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  simp [mvpolyCoeffSumDef_18]

theorem aux_lem_10125 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_18 (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mvpolyCoeffSumDef_18]
  · simp [mvpolyCoeffSumDef_18, support_monomial, hc]

theorem mvpoly_eq_zero_lem_60 : mvpolyCoeffSumDef_18 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyCoeffSumDef_18]

theorem mvpoly_eq_lem_190 : mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_10125, Int.natAbs_one]

theorem sum_le_of_mvpoly_finset_lem_16 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_18 (f j) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_18 mvpoly_eq_zero_lem_60.le le_of_mvpoly_lem_32 s f

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
  calc mvpolyCoeffSumDef_18 (P * Q)
      = mvpolyCoeffSumDef_18 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_finset_lem_16 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (sum_le_of_mvpoly_finset_lem_16 _ _).trans_eq <| by simp_rw [aux_lem_10125]
    _ = mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
        simp_rw [mvpolyCoeffSumDef_18, Finset.sum_mul_sum, Int.natAbs_mul]

theorem le_of_mvpoly_lem_84 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyCoeffSumDef_18 (P ^ k) ≤ mvpolyCoeffSumDef_18 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_190]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_3 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_18 (f j) :=
  Finset.le_prod_of_submultiplicative mvpolyCoeffSumDef_18 mvpoly_eq_lem_190.le le_of_mvpoly_lem_131 s f

theorem aux_le_lem_5716 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem mvpoly_lem_55 (c : ℤ) : mvpolyCoeffSumDef_18 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, aux_lem_10125]

theorem mvpoly_eq_lem_168 (i : σ) : mvpolyCoeffSumDef_18 (X i : MvPolynomial σ ℤ) = 1 :=
  aux_lem_10125 _ 1

end aux_sym_4781
