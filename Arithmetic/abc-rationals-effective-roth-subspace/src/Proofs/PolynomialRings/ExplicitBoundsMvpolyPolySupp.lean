import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace ExplicitBounds
open MvPolynomial

variable {σ : Type}

def mvpolyPolySuppDef_48 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem tot_deg_le_lem_126 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem coeff_sum_mem_of_mvpoly_poly_lem_40 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mvpolyPolySuppDef_48 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 support_add, coeff_sum_mem_of_mvpoly_poly_lem_40 Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_40 Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem mvpoly_poly_supp_le_lem_90 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  simp [mvpolyPolySuppDef_48]

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mvpolyPolySuppDef_48]
  · simp [mvpolyPolySuppDef_48, support_monomial, hc]

theorem mvpoly_poly_eq_zero_lem_252 : mvpolyPolySuppDef_48 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyPolySuppDef_48]

theorem mvpoly_poly_prod_le_lem_10 : mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_one]

theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyPolySuppDef_48 (f j) :=
  Finset.le_sum_of_subadditive mvpolyPolySuppDef_48 mvpoly_poly_eq_zero_lem_252.le mvpoly_poly_supp_le_lem_46 s f

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P * Q) ≤ mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
  calc mvpolyPolySuppDef_48 (P * Q)
      = mvpolyPolySuppDef_48 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (sum_le_of_mvpoly_poly_lem_54 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (sum_le_of_mvpoly_poly_lem_54 _ _).trans_eq <| by simp_rw [mvpoly_poly_supp_eq_zero_lem_6]
    _ = mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
        simp_rw [mvpolyPolySuppDef_48, Finset.sum_mul_sum, Int.natAbs_mul]

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyPolySuppDef_48 (P ^ k) ≤ mvpolyPolySuppDef_48 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_prod_le_lem_10]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyPolySuppDef_48 (f j) :=
  Finset.le_prod_of_submultiplicative mvpolyPolySuppDef_48 mvpoly_poly_prod_le_lem_10.le mvpoly_poly_le_lem_272 s f

theorem abs_le_lem_1302 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem mvpoly_poly_supp_le_lem_40 (c : ℤ) : mvpolyPolySuppDef_48 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]

theorem mvpoly_poly_matrix_le_lem_12 (i : σ) : mvpolyPolySuppDef_48 (X i : MvPolynomial σ ℤ) = 1 :=
  mvpoly_poly_supp_eq_zero_lem_6 _ 1

end ExplicitBounds
