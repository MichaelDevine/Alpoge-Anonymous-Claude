import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open MvPolynomial Arithmetic2.V.EffectiveForm

variable {σ τ : Type}

section Size

def IsMvpolyPolySuppLePred22 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_abs_mem_of_mvpoly_poly_lem_2 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    IsMvpolyPolySuppLePred22 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_62 (P Q : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (P + Q) ≤ IsMvpolyPolySuppLePred22 P + IsMvpolyPolySuppLePred22 Q := by
  classical
  rw [coeff_abs_mem_of_mvpoly_poly_lem_2 (support_add (p := P) (q := Q)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_abs_mem_of_mvpoly_poly_lem_2 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem mvpoly_poly_supp_le_lem_70 (P : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (-P) = IsMvpolyPolySuppLePred22 P := by
  simp [IsMvpolyPolySuppLePred22, support_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_le_lem_102 (m : σ →₀ ℕ) (c : ℤ) : IsMvpolyPolySuppLePred22 (monomial m c) = c.natAbs := by
  classical
  unfold IsMvpolyPolySuppLePred22
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem mvpoly_poly_eq_lem_2614 : IsMvpolyPolySuppLePred22 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_le_lem_102]; rfl

theorem sum_le_of_mvpoly_poly_lem_34 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [IsMvpolyPolySuppLePred22]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans (Nat.add_le_add_left ih _)

theorem combinatorics_graph_le_of_mvpoly_poly_lem_26 (P Q : MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (P * Q) ≤ IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc IsMvpolyPolySuppLePred22 (P * Q)
      = IsMvpolyPolySuppLePred22 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, IsMvpolyPolySuppLePred22 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_34 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_34 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => mvpoly_poly_supp_le_lem_102 _ _))
    _ = IsMvpolyPolySuppLePred22 P * IsMvpolyPolySuppLePred22 Q := by
        unfold IsMvpolyPolySuppLePred22
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem artin_galois_le_of_mvpoly_poly_lem_20 (P : MvPolynomial σ ℤ) (k : ℕ) : IsMvpolyPolySuppLePred22 (P ^ k) ≤ IsMvpolyPolySuppLePred22 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_eq_lem_2614]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_28 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    IsMvpolyPolySuppLePred22 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, IsMvpolyPolySuppLePred22 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_eq_lem_2614]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem mvpoly_poly_prop_lem_302 {g e : ℕ} (b : σ) (he : e ≤ g) : Bounded2 g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := mvpoly_poly_supp_le_lem_102 (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change IsMvpolyPolySuppLePred22 _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem mvpoly_poly_inj_le_lem_8 {g : ℕ} (a : σ) (hg : 1 ≤ g) : Bounded2 g (X a : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_prop_lem_302 (g := g) a hg

theorem polynomial_rings_prop_of_mvpoly_poly_lem_626 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : Bounded2 g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ IsMvpolyPolySuppLePred22 (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [IsMvpolyPolySuppLePred22]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show IsMvpolyPolySuppLePred22 (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [mvpoly_poly_supp_le_lem_102]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      IsMvpolyPolySuppLePred22 (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_
      rw [C_apply, mvpoly_poly_supp_le_lem_102]
      refine le_trans (Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_poly_lem_28 _ _).trans
        (Finset.prod_le_one fun i _ =>
          (artin_galois_le_of_mvpoly_poly_lem_20 _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change IsMvpolyPolySuppLePred22 _ ≤ _
  exact ((sum_le_of_mvpoly_poly_lem_34 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1060 {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : Bounded2 g A) (hB : Bounded2 g B) (l : σ) :
    Bounded2 (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change IsMvpolyPolySuppLePred22 _ ≤ _
    rw [← hneg]
    refine (combinatorics_graph_le_of_mvpoly_poly_lem_62 _ _).trans ?_
    rw [mvpoly_poly_supp_le_lem_70]
    have hX : IsMvpolyPolySuppLePred22 (X l * B) ≤ IsMvpolyPolySuppLePred22 B := by
      refine (combinatorics_graph_le_of_mvpoly_poly_lem_26 _ _).trans ?_
      show IsMvpolyPolySuppLePred22 (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [mvpoly_poly_supp_le_lem_102]
      simp
    have hA2 : IsMvpolyPolySuppLePred22 A ≤ 2 ^ g := hA.2
    have val_fld_2436 : IsMvpolyPolySuppLePred22 B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
