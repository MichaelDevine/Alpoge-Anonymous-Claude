module
public import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial

namespace PolynomialRingsNs506

variable {σ : Type}

theorem coeff_sum_mem_of_mvpoly_poly_lem_40 (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    mvpolyPolySuppDef_48 P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold mvpolyPolySuppDef_48
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mvpoly_poly_eq_zero_lem_252 : mvpolyPolySuppDef_48 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mvpolyPolySuppDef_48]

theorem mvpoly_poly_supp_le_lem_90 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  simp [mvpolyPolySuppDef_48, support_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 (P + Q) (P.support ∪ Q.support) support_add,
    coeff_sum_mem_of_mvpoly_poly_lem_40 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeff_sum_mem_of_mvpoly_poly_lem_40 Q (P.support ∪ Q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_252]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvpoly_poly_eq_zero_lem_252]
  · simp [mvpolyPolySuppDef_48, support_monomial, hc]

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P * Q) ≤ mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  unfold mvpolyPolySuppDef_48
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul]

theorem mvpoly_poly_prod_le_lem_10 : mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', mvpoly_poly_supp_eq_zero_lem_6]
  rfl

theorem prod_le_of_mvpoly_poly_lem_6 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mvpolyPolySuppDef_48 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_prod_le_lem_10]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (n : ℕ) : mvpolyPolySuppDef_48 (P ^ n) ≤ mvpolyPolySuppDef_48 P ^ n := by
  simpa using prod_le_of_mvpoly_poly_lem_6 (Finset.range n) fun _ => P

theorem tot_deg_le_of_mvpoly_poly_lem_256 (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤ P.totalDegree := by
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
    mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_48 P := by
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

theorem supp_coeff_le_of_mvpoly_poly_lem_22 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (ha : P.totalDegree ≤ a)
    (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, ConvexMeasurePermNs X b (Q i)) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i).totalDegree ≤ a * b ∧
      mvpolyPolySuppDef_48 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) ≤ (P.coeff d).natAbs * X ^ (a * b) := by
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
  · calc mvpolyPolySuppDef_48 (C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ mvpolyPolySuppDef_48 (C (P.coeff d)) * mvpolyPolySuppDef_48 (∏ i ∈ d.support, Q i ^ d i) := mvpoly_poly_le_lem_272 _ _
      _ ≤ (P.coeff d).natAbs * ∏ i ∈ d.support, X ^ (b * d i) := by
        rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
        refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_poly_lem_6 _ _).trans (Finset.prod_le_prod fun i _ => ?_))
        rw [pow_mul]
        exact (mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _)
      _ ≤ (P.coeff d).natAbs * X ^ (a * b) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, mul_comm a b]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.mul_le_mul_left _ hsum))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_924 {X a b : ℕ} (hX : 1 ≤ X) (P : MvPolynomial σ ℤ) (Q : σ → MvPolynomial τ ℤ)
    (hP : ConvexMeasurePermNs X a P) (hQ : ∀ i, ConvexMeasurePermNs X b (Q i)) : ConvexMeasurePermNs X (a + a * b) (aeval Q P) := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    exact (supp_coeff_le_of_mvpoly_poly_lem_22 hX P hP.1 Q hQ hd).1.trans (Nat.le_add_left _ _)
  · calc mvpolyPolySuppDef_48 (∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i)
        ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * X ^ (a * b) :=
          (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun d hd => (supp_coeff_le_of_mvpoly_poly_lem_22 hX P hP.1 Q hQ hd).2)
      _ = mvpolyPolySuppDef_48 P * X ^ (a * b) := by rw [← Finset.sum_mul]; rfl
      _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hP.2
      _ = X ^ (a + a * b) := (pow_add _ _ _).symm

end PolynomialRingsNs506

open PolynomialRingsNs506 in
theorem polynomial_rings_le_lem_1276 : MvpolyPolyDerivStruct30 := by
  intro σ X a b P P' hX
  have hX1 : 1 ≤ X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩ hab
    exact ⟨h1.trans hab, h2.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(totalDegree_neg P).le.trans h1, (mvpoly_poly_supp_le_lem_90 P).le.trans h2⟩
  · rintro ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max h1 h_eq_hyp_8490).trans (Nat.le_succ _)), ?_⟩
    calc mvpolyPolySuppDef_48 (P + P') ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 P' := mvpoly_poly_supp_le_lem_46 _ _
      _ ≤ X ^ max a b + X ^ max a b :=
        Nat.add_le_add (h2.trans (Nat.pow_le_pow_right hX1 (le_max_left _ _)))
          (h2'.trans (Nat.pow_le_pow_right hX1 (le_max_right _ _)))
      _ = 2 * X ^ max a b := by ring
      _ ≤ X * X ^ max a b := Nat.mul_le_mul_right _ hX
      _ = X ^ (max a b + 1) := by ring
  · rintro ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
    exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h1 h_eq_hyp_8490),
      (mvpoly_poly_le_lem_272 _ _).trans ((Nat.mul_le_mul h2 h2').trans_eq (pow_add _ _ _).symm)⟩
  · rintro i ⟨h1, h2⟩
    refine ⟨(deriv_tot_deg_le_of_mvpoly_poly_lem_30 P i).trans (h1.trans (by omega)), ?_⟩
    calc mvpolyPolySuppDef_48 (pderiv i P) ≤ P.totalDegree * mvpolyPolySuppDef_48 P := deriv_tot_deg_le_of_mvpoly_poly_lem_8 P i
      _ ≤ X ^ b * X ^ b := Nat.mul_le_mul (h1.trans (Nat.lt_pow_self hX).le) h2
      _ = X ^ (2 * b) := by ring
  · intro τ Q hP hQ
    exact polynomial_rings_prop_of_mvpoly_poly_lem_924 hX1 P Q hP hQ

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
