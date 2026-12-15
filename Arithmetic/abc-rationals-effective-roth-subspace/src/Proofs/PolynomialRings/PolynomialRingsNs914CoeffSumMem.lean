import Proofs.PolynomialRings.ExplicitBoundsMvpolyPolySupp
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs914
open MvPolynomial

namespace PolynomialRingsNs2310

variable {σ : Type}

theorem coeff_sum_mem_of_mvpoly_poly_lem_40 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    ExplicitBounds.mvpolyPolySuppDef_48 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold ExplicitBounds.mvpolyPolySuppDef_48
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mvpoly_poly_eq_zero_lem_252 : ExplicitBounds.mvpolyPolySuppDef_48 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [ExplicitBounds.mvpolyPolySuppDef_48]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (P + Q) ≤ ExplicitBounds.mvpolyPolySuppDef_48 P + ExplicitBounds.mvpolyPolySuppDef_48 Q :=
    by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_40 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_40 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds.mvpolyPolySuppDef_48 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ExplicitBounds.mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpoly_poly_eq_zero_lem_252]
  · simp [ExplicitBounds.mvpolyPolySuppDef_48, support_monomial, hc]

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : ExplicitBounds.mvpolyPolySuppDef_48 (P * Q) ≤ ExplicitBounds.mvpolyPolySuppDef_48 P * ExplicitBounds.mvpolyPolySuppDef_48 Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  unfold ExplicitBounds.mvpolyPolySuppDef_48
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul]

theorem mvpoly_poly_prod_le_lem_10 : ExplicitBounds.mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mvpoly_poly_supp_eq_zero_lem_6]
  rfl

theorem prod_le_of_mvpoly_poly_lem_6 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ExplicitBounds.mvpolyPolySuppDef_48 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ExplicitBounds.mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_prod_le_lem_10]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (n : ℕ) : ExplicitBounds.mvpolyPolySuppDef_48 (P ^ n) ≤ ExplicitBounds.mvpolyPolySuppDef_48 P ^ n := by
  simpa using prod_le_of_mvpoly_poly_lem_6 (Finset.range n) fun _ => P

theorem tot_deg_le_of_mvpoly_poly_lem_256 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_8 (P : MvPolynomial σ ℤ) (i : σ) :
    ExplicitBounds.mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * ExplicitBounds.mvpolyPolySuppDef_48 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (tot_deg_le_of_mvpoly_poly_lem_256 P ha i)

variable {τ : Type}

end PolynomialRingsNs2310

end ExplicitBounds.MatrixLinearNs1236.PolynomialRingsNs914
