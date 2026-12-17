import Proofs.MvPolynomial.MvpolyExpLogDefs

noncomputable section

namespace aux_sym_5167.aux_sym_7037.MvpolyFinsetNs2

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def aux_sym_272 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem mvpoly_eq_lem_183 (p : MvPolynomial σ ℤ) : aux_sym_5460 p = p.totalDegree + aux_sym_272 p := rfl

theorem aux_sym_8592 (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    aux_sym_272 p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem aux_lem_32506 (p q : MvPolynomial σ ℤ) : aux_sym_272 (p + q) ≤ aux_sym_272 p + aux_sym_272 q := by
  rw [aux_sym_8592 (p + q) support_add, aux_sym_8592 p (S := p.support ∪ q.support) Finset.subset_union_left,
    aux_sym_8592 q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem eq_of_mvpoly_lem_273 (p : MvPolynomial σ ℤ) : aux_sym_272 (-p) = aux_sym_272 p := by
  rw [aux_sym_8592 (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem le_of_mvpoly_lem_48 (p q : MvPolynomial σ ℤ) : aux_sym_272 (p - q) ≤ aux_sym_272 p + aux_sym_272 q := by
  rw [sub_eq_add_neg, ← eq_of_mvpoly_lem_273 q]
  exact aux_lem_32506 _ _

theorem aux_eq_lem_1893 (m : σ →₀ ℕ) (a : ℤ) : aux_sym_272 (monomial m a) = a.natAbs := by
  rw [aux_sym_8592 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem sum_le_of_mvpoly_finset_lem_14 {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : aux_sym_272 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, aux_sym_272 (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [aux_sym_272]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (aux_lem_32506 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_eq_lem_80 (i : σ) : aux_sym_272 (X i : MvPolynomial σ ℤ) = 1 := aux_eq_lem_1893 _ _

theorem mvpoly_eq_lem_90 (i j : σ) : aux_sym_272 (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, aux_eq_lem_1893]
  rfl

theorem le_of_mvpoly_lem_4 (f : σ → τ) (p : MvPolynomial σ ℤ) : aux_sym_272 (rename f p) ≤ aux_sym_272 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (sum_le_of_mvpoly_finset_lem_14 _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, aux_eq_lem_1893])

theorem le_of_mvpoly_lem_114 (f : σ → τ) (p : MvPolynomial σ ℤ) : aux_sym_5460 (rename f p) ≤ aux_sym_5460 p :=
  Nat.add_le_add (totalDegree_rename_le f p) (le_of_mvpoly_lem_4 f p)

theorem mvpoly_le_lem_120 (i : σ) (p : MvPolynomial σ ℤ) : aux_sym_272 (pderiv i p) ≤ aux_sym_272 p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (sum_le_of_mvpoly_finset_lem_14 _ _).trans ?_
  rw [aux_sym_272, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, aux_eq_lem_1893, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem le_of_mvpoly_lem_167 (p q : MvPolynomial σ ℤ) : aux_sym_5460 (p - q) ≤ aux_sym_5460 p + aux_sym_5460 q := by
  have h1 := totalDegree_sub p q
  have h2 := le_of_mvpoly_lem_48 p q
  rw [mvpoly_eq_lem_183, mvpoly_eq_lem_183, mvpoly_eq_lem_183]
  omega

theorem mvpoly_eq_lem_115 (i : σ) : aux_sym_5460 (X i : MvPolynomial σ ℤ) = 2 := by rw [mvpoly_eq_lem_183, totalDegree_X, mvpoly_eq_lem_80]

theorem mvpoly_le_lem_85 (i j : σ) : aux_sym_5460 (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [mvpoly_eq_lem_183, mvpoly_eq_lem_90]
  omega

end aux_sym_5167.aux_sym_7037.MvpolyFinsetNs2
