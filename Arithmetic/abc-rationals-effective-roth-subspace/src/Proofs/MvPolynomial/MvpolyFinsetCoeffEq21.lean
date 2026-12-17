import Proofs.MvPolynomial.MvpolyFinsetCoeff25
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace aux_sym_4781.AuxNs3157.MvpolyFinsetNs6
open MvPolynomial

namespace MvpolyFinsetNs11

variable {σ : Type}

theorem coeff_sum_eq_of_mvpoly_lem_52 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    aux_sym_4781.mvpolyCoeffSumDef_18 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold aux_sym_4781.mvpolyCoeffSumDef_18
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mvpoly_eq_zero_lem_60 : aux_sym_4781.mvpolyCoeffSumDef_18 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [aux_sym_4781.mvpolyCoeffSumDef_18]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (P + Q) ≤ aux_sym_4781.mvpolyCoeffSumDef_18 P + aux_sym_4781.mvpolyCoeffSumDef_18 Q :=
    by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_52 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_52 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_52 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_finset_lem_16 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_sym_4781.mvpolyCoeffSumDef_18 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_4781.mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_zero_lem_60]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_10125 (m : σ →₀ ℕ) (c : ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpoly_eq_zero_lem_60]
  · simp [aux_sym_4781.mvpolyCoeffSumDef_18, support_monomial, hc]

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : aux_sym_4781.mvpolyCoeffSumDef_18 (P * Q) ≤ aux_sym_4781.mvpolyCoeffSumDef_18 P * aux_sym_4781.mvpolyCoeffSumDef_18 Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  unfold aux_sym_4781.mvpolyCoeffSumDef_18
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, aux_lem_10125, Int.natAbs_mul]

theorem mvpoly_eq_lem_190 : aux_sym_4781.mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', aux_lem_10125]
  rfl

theorem prod_le_of_mvpoly_finset_lem_3 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    aux_sym_4781.mvpolyCoeffSumDef_18 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, aux_sym_4781.mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_lem_190]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem le_of_mvpoly_lem_84 (P : MvPolynomial σ ℤ) (n : ℕ) : aux_sym_4781.mvpolyCoeffSumDef_18 (P ^ n) ≤ aux_sym_4781.mvpolyCoeffSumDef_18 P ^ n := by
  simpa using prod_le_of_mvpoly_finset_lem_3 (Finset.range n) fun _ => P

theorem mvpoly_le_lem_232 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem aux_sym_6705 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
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

theorem mvpoly_le_lem_128 (P : MvPolynomial σ ℤ) (i : σ) :
    aux_sym_4781.mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * aux_sym_4781.mvpolyCoeffSumDef_18 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, aux_lem_10125, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (mvpoly_le_lem_232 P ha i)

variable {τ : Type}

end MvpolyFinsetNs11

end aux_sym_4781.AuxNs3157.MvpolyFinsetNs6
