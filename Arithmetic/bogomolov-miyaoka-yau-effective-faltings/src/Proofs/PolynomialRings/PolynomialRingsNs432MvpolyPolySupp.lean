import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs10

noncomputable section

namespace Arithmetic2.EffectiveForm.PolynomialRingsNs432

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def mvpolyPolySuppDef (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem mvpoly_poly_supp_mem_lem_90 (p : MvPolynomial σ ℤ) : linear_recurrence_exists_of_abs_lem p = p.totalDegree + mvpolyPolySuppDef p := rfl

theorem coeff_sum_mem_of_mvpoly_poly_lem_54 (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    mvpolyPolySuppDef p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem core_arithmetic_eq_lem_25094 (p q : MvPolynomial σ ℤ) : mvpolyPolySuppDef (p + q) ≤ mvpolyPolySuppDef p + mvpolyPolySuppDef q := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_54 (p + q) support_add, coeff_sum_mem_of_mvpoly_poly_lem_54 p (S := p.support ∪ q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_54 q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1306 (p : MvPolynomial σ ℤ) : mvpolyPolySuppDef (-p) = mvpolyPolySuppDef p := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_54 (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem polynomial_rings_le_of_mvpoly_poly_lem_50 (p q : MvPolynomial σ ℤ) : mvpolyPolySuppDef (p - q) ≤ mvpolyPolySuppDef p + mvpolyPolySuppDef q := by
  rw [sub_eq_add_neg, ← polynomial_rings_eq_of_mvpoly_poly_lem_1306 q]
  exact core_arithmetic_eq_lem_25094 _ _

theorem mvpoly_poly_supp_le_lem_26 (m : σ →₀ ℕ) (a : ℤ) : mvpolyPolySuppDef (monomial m a) = a.natAbs := by
  rw [coeff_sum_mem_of_mvpoly_poly_lem_54 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem mvpoly_poly_abs_le_lem_36 {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : mvpolyPolySuppDef (∑ i ∈ S, f i) ≤ ∑ i ∈ S, mvpolyPolySuppDef (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [mvpolyPolySuppDef]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (core_arithmetic_eq_lem_25094 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_eq_lem_980 (i : σ) : mvpolyPolySuppDef (X i : MvPolynomial σ ℤ) = 1 := mvpoly_poly_supp_le_lem_26 _ _

theorem mvpoly_poly_le_lem_142 (i j : σ) : mvpolyPolySuppDef (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, mvpoly_poly_supp_le_lem_26]
  rfl

theorem mvpoly_poly_le_lem_4 (f : σ → τ) (p : MvPolynomial σ ℤ) : mvpolyPolySuppDef (rename f p) ≤ mvpolyPolySuppDef p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (mvpoly_poly_abs_le_lem_36 _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, mvpoly_poly_supp_le_lem_26])

theorem mvpoly_poly_deriv_le_lem_18 (f : σ → τ) (p : MvPolynomial σ ℤ) : linear_recurrence_exists_of_abs_lem (rename f p) ≤ linear_recurrence_exists_of_abs_lem p :=
  Nat.add_le_add (totalDegree_rename_le f p) (mvpoly_poly_le_lem_4 f p)

theorem mvpoly_poly_deriv_le_lem_8 (i : σ) (p : MvPolynomial σ ℤ) : mvpolyPolySuppDef (pderiv i p) ≤ mvpolyPolySuppDef p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (mvpoly_poly_abs_le_lem_36 _ _).trans ?_
  rw [mvpolyPolySuppDef, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, mvpoly_poly_supp_le_lem_26, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem polynomial_rings_le_of_mvpoly_poly_lem_190 (p q : MvPolynomial σ ℤ) : linear_recurrence_exists_of_abs_lem (p - q) ≤ linear_recurrence_exists_of_abs_lem p + linear_recurrence_exists_of_abs_lem q := by
  have h1 := totalDegree_sub p q
  have h2 := polynomial_rings_le_of_mvpoly_poly_lem_50 p q
  rw [mvpoly_poly_supp_mem_lem_90, mvpoly_poly_supp_mem_lem_90, mvpoly_poly_supp_mem_lem_90]
  omega

theorem mvpoly_poly_tot_deg_le_lem_140 (i : σ) : linear_recurrence_exists_of_abs_lem (X i : MvPolynomial σ ℤ) = 2 := by rw [mvpoly_poly_supp_mem_lem_90, totalDegree_X, mvpoly_poly_eq_lem_980]

theorem mvpoly_poly_le_lem_72 (i j : σ) : linear_recurrence_exists_of_abs_lem (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [mvpoly_poly_supp_mem_lem_90, mvpoly_poly_le_lem_142]
  omega

end Arithmetic2.EffectiveForm.PolynomialRingsNs432
