module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial

namespace MvpolyFinsetNs4

variable {σ : Type}

theorem coeff_sum_eq_of_mvpoly_lem_52 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyCoeffSumDef_18 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mvpolyCoeffSumDef_18
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mvpoly_eq_zero_lem_60 : mvpolyCoeffSumDef_18 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyCoeffSumDef_18]

theorem eq_of_mvpoly_lem_133 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (-P) = mvpolyCoeffSumDef_18 P := by
  simp [mvpolyCoeffSumDef_18, support_neg, Int.natAbs_neg]

theorem le_of_mvpoly_lem_32 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P + Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_52 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_eq_of_mvpoly_lem_52 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_52 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_finset_lem_16 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_zero_lem_60]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (le_of_mvpoly_lem_32 _ _).trans (Nat.add_le_add_left ih _)

theorem aux_lem_10125 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_18 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpoly_eq_zero_lem_60]
  · simp [mvpolyCoeffSumDef_18, support_monomial, hc]

theorem le_of_mvpoly_lem_131 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P * Q) ≤ mvpolyCoeffSumDef_18 P * mvpolyCoeffSumDef_18 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  unfold mvpolyCoeffSumDef_18
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, aux_lem_10125, Int.natAbs_mul]

theorem mvpoly_eq_lem_190 : mvpolyCoeffSumDef_18 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', aux_lem_10125]
  rfl

theorem prod_le_of_mvpoly_finset_lem_3 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyCoeffSumDef_18 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_eq_lem_190]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem le_of_mvpoly_lem_84 (P : MvPolynomial σ ℤ) (n : ℕ) : mvpolyCoeffSumDef_18 (P ^ n) ≤ mvpolyCoeffSumDef_18 P ^ n := by
  simpa using prod_le_of_mvpoly_finset_lem_3 (Finset.range n) fun _ => P

theorem mvpoly_le_lem_232 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem aux_sym_6705 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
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
    mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_18 P := by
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

theorem aux_lem_8007 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, aux_sym_270 X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      mvpolyCoeffSumDef_18 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
  have hsum : ∑ i ∈ d.support, d i ≤ a := (le_totalDegree hd).trans ha
  constructor
  · calc (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree
        ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, Q i ^ d i).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ∑ i ∈ d.support, d i * b := by
        rw [totalDegree_C]
        refine Nat.add_le_add_left ((totalDegree_finsetProd _ _).trans
          (Finset.sum_le_sum fun i _ => ?_)) _
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hQ i).1)
      _ ≤ a * b := by
        rw [zero_add, ← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ hsum
  · calc mvpolyCoeffSumDef_18 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ mvpolyCoeffSumDef_18 (C (P.coeff d)) * mvpolyCoeffSumDef_18 (∏ i ∈ d.support, Q i ^ d i) := le_of_mvpoly_lem_131 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, aux_lem_10125]
        refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_3 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem aeval_of_mvpoly_lem_83 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : aux_sym_270 X a P) (hQ : ∀ i, aux_sym_270 X b (Q i)) : aux_sym_270 X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (aux_lem_8007 hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc mvpolyCoeffSumDef_18 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun d hd => (aux_lem_8007 hX P hP.1 Q hQ hd).2)
      _ = mvpolyCoeffSumDef_18 P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end MvpolyFinsetNs4

open MvpolyFinsetNs4 in
theorem aux_lem_21592 : mvpolyAevalDef_75 := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (eq_of_mvpoly_lem_133 P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 h_step_48525).trans (Nat.le_succ _)), ?_⟩
    calc mvpolyCoeffSumDef_18 (P + P') ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 P' := le_of_mvpoly_lem_32 _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 h_step_48525),
      (le_of_mvpoly_lem_131 _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(aux_sym_6705 P i).trans (h1.trans (by omega)), ?_⟩
    calc mvpolyCoeffSumDef_18 (pderiv i P) ≤ P.totalDegree * mvpolyCoeffSumDef_18 P := mvpoly_le_lem_128 P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact aeval_of_mvpoly_lem_83 hX1 P Q hP hQ

end aux_sym_5167.aux_sym_10678.AuxNs6472
