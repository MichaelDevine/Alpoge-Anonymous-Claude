import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {σ τ : Type}

section Size

def mvpolyCoeffSumDef_22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_finset_lem_3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyCoeffSumDef_22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem le_of_mvpoly_lem_175 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_finset_lem_3 (support_add (p := P) (q := Q)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_eq_of_finset_lem_3 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem eq_of_mvpoly_lem_107 (P : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (-P) = mvpolyCoeffSumDef_22 P := by
  simp [mvpolyCoeffSumDef_22, support_neg, Int.natAbs_neg]

theorem aux_lem_17249 (m : σ →₀ ℕ) (c : ℤ) : mvpolyCoeffSumDef_22 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyCoeffSumDef_22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem mvpoly_eq_lem_236 : mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, aux_lem_17249]; rfl

theorem sum_le_of_mvpoly_finset_lem_10 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_175 _ _).trans (Nat.add_le_add_left ih _)

theorem le_of_mvpoly_lem_62 (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc mvpolyCoeffSumDef_22 (P * Q)
      = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, mvpolyCoeffSumDef_22 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_finset_lem_10 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_finset_lem_10 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => aux_lem_17249 _ _))
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
        unfold mvpolyCoeffSumDef_22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem le_of_mvpoly_lem_65 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyCoeffSumDef_22 (P ^ k) ≤ mvpolyCoeffSumDef_22 P ^ k := by
  induction k with
  | zero => simp [mvpoly_eq_lem_236]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_finset_lem_11 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyCoeffSumDef_22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_eq_lem_236]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem mvpoly_lem_247 {g e : ℕ} (b : σ) (he : e ≤ g) : aux_sym_388 g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := aux_lem_17249 (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change mvpolyCoeffSumDef_22 _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem mvpoly_lem_226 {g : ℕ} (a : σ) (hg : 1 ≤ g) : aux_sym_388 g (X a : MvPolynomial σ ℤ) := by
  simpa using mvpoly_lem_247 (g := g) a hg

theorem of_mvpoly_lem_233 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : aux_sym_388 g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ mvpolyCoeffSumDef_22 (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [mvpolyCoeffSumDef_22]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show mvpolyCoeffSumDef_22 (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [aux_lem_17249]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      mvpolyCoeffSumDef_22 (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (le_of_mvpoly_lem_62 _ _).trans ?_
      rw [C_apply, aux_lem_17249]
      refine le_trans (Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_finset_lem_11 _ _).trans
        (Finset.prod_le_one fun i _ =>
          (le_of_mvpoly_lem_65 _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change mvpolyCoeffSumDef_22 _ ≤ _
  exact ((sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem of_mvpoly_lem_424 {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : aux_sym_388 g A) (hB : aux_sym_388 g B) (l : σ) :
    aux_sym_388 (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change mvpolyCoeffSumDef_22 _ ≤ _
    rw [← hneg]
    refine (le_of_mvpoly_lem_175 _ _).trans ?_
    rw [eq_of_mvpoly_lem_107]
    have hX : mvpolyCoeffSumDef_22 (X l * B) ≤ mvpolyCoeffSumDef_22 B := by
      refine (le_of_mvpoly_lem_62 _ _).trans ?_
      show mvpolyCoeffSumDef_22 (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [aux_lem_17249]
      simp
    have hA2 : mvpolyCoeffSumDef_22 A ≤ 2 ^ g := hA.2
    have aux_sym_4104 : mvpolyCoeffSumDef_22 B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end aux_sym_5167.AuxNs436.AuxNs2523
