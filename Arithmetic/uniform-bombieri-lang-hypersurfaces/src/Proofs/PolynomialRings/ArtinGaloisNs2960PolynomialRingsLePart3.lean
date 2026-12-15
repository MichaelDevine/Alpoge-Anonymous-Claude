module
public import Proofs.ArtinGalois.ArtinGaloisNs2960MvpolyPoly380

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial

variable {σ : Type}

theorem polynomial_rings_le_lem_1070 {f g : σ →₀ ℕ} (h : f ≤ g) : (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

theorem polynomial_rings_le_lem_1352 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := polynomial_rings_le_lem_1070 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

theorem tot_deg_le_lem_126 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

theorem coeff_sum_mem_of_mvpoly_poly_lem_40 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    mvpolyPolySuppDef_48 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem mvpoly_poly_supp_le_lem_46 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P + Q) ≤ mvpolyPolySuppDef_48 P + mvpolyPolySuppDef_48 Q := by
  classical
  rw [coeff_sum_mem_of_mvpoly_poly_lem_40 (support_add (p := P) (q := Q)),
    coeff_sum_mem_of_mvpoly_poly_lem_40 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_mem_of_mvpoly_poly_lem_40 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem mvpoly_poly_supp_le_lem_90 (P : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (-P) = mvpolyPolySuppDef_48 P := by
  simp [mvpolyPolySuppDef_48, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvpoly_poly_supp_eq_zero_lem_6 (m : σ →₀ ℕ) (c : ℤ) : mvpolyPolySuppDef_48 (monomial m c) = c.natAbs := by
  classical
  unfold mvpolyPolySuppDef_48
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem mvpoly_poly_eq_zero_lem_252 : mvpolyPolySuppDef_48 (0 : MvPolynomial σ ℤ) = 0 := by simp [mvpolyPolySuppDef_48]

theorem mvpoly_poly_prod_le_lem_10 : mvpolyPolySuppDef_48 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, mvpoly_poly_supp_eq_zero_lem_6]; rfl

theorem sum_le_of_mvpoly_poly_lem_54 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyPolySuppDef_48 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_eq_zero_lem_252]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (mvpoly_poly_supp_le_lem_46 _ _).trans (Nat.add_le_add_left ih _)

theorem mvpoly_poly_le_lem_272 (P Q : MvPolynomial σ ℤ) : mvpolyPolySuppDef_48 (P * Q) ≤ mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
  calc mvpolyPolySuppDef_48 (P * Q)
      = mvpolyPolySuppDef_48 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        congr 1
        conv_lhs => rw [P.as_sum, Q.as_sum]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, monomial_mul]
    _ ≤ ∑ a ∈ P.support, mvpolyPolySuppDef_48 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_of_mvpoly_poly_lem_54 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (sum_le_of_mvpoly_poly_lem_54 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => mvpoly_poly_supp_eq_zero_lem_6 _ _))
    _ = mvpolyPolySuppDef_48 P * mvpolyPolySuppDef_48 Q := by
        unfold mvpolyPolySuppDef_48
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem mvpoly_poly_le_lem_182 (P : MvPolynomial σ ℤ) (k : ℕ) : mvpolyPolySuppDef_48 (P ^ k) ≤ mvpolyPolySuppDef_48 P ^ k := by
  induction k with
  | zero => simp [mvpoly_poly_prod_le_lem_10]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_6 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvpolyPolySuppDef_48 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mvpolyPolySuppDef_48 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpoly_poly_prod_le_lem_10]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem abs_le_lem_1302 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [pow_succ]
    have h1 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem tot_deg_le_of_mvpoly_poly_lem_138 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, ConvexMeasurePermNs X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      mvpolyPolySuppDef_48 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have mvpoly_poly_tot_deg_le_lem_206 : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have IsPolyCoeffNatDegLePred6 : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [mvpoly_poly_tot_deg_le_lem_206, IsPolyCoeffNatDegLePred6]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finset_prod _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (mvpoly_poly_le_lem_272 _ _).trans ?_
    rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]
    refine Nat.mul_le_mul_left _ ((prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_)
    calc ∏ i ∈ m.support, mvpolyPolySuppDef_48 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

theorem polynomial_rings_lt_lem_240 : MvpolyPolyDerivStruct30 := by
  intro σ X a b P P' hX
  have hX1 : 0 < X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hd, hn⟩ hab
    exact ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨hd, hn⟩
    exact ⟨by rw [totalDegree_neg]; exact hd, by rw [mvpoly_poly_supp_le_lem_90]; exact hn⟩
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _)), ?_⟩
    refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
    have h1 : X ^ a ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_left _ _)
    have h2 : X ^ b ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'), ?_⟩
    rw [pow_add]
    exact (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul hn hn')
  · rintro i ⟨hd, hn⟩
    have hsum : pderiv i P = ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => pderiv_monomial
    rw [hsum]
    constructor
    · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (tot_deg_le_lem_126 _ _).trans ((polynomial_rings_le_lem_1070 tsub_le_self).trans ?_)
      exact (le_totalDegree hm).trans (hd.trans (by omega))
    · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
      calc ∑ m ∈ P.support, mvpolyPolySuppDef_48 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _ ((polynomial_rings_le_lem_1352 m i).trans ((le_totalDegree hm).trans hd))
        _ = mvpolyPolySuppDef_48 P * b := by rw [mvpolyPolySuppDef_48, Finset.sum_mul]
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (abs_le_lem_1302 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · intro τ Q ⟨hd, hn⟩ hQ
    have hsum : aeval Q P = ∑ m ∈ P.support, aeval Q (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
    have hm : ∀ m ∈ P.support, b * (m.sum fun _ e => e) ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [hsum]
    constructor
    · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hmem => ?_)
      exact ((tot_deg_le_of_mvpoly_poly_lem_138 Q hQ m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
    · refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
      calc ∑ m ∈ P.support, mvpolyPolySuppDef_48 (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hmem => (tot_deg_le_of_mvpoly_poly_lem_138 Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (hm m hmem)))
        _ = mvpolyPolySuppDef_48 P * X ^ (a * b) := by rw [mvpolyPolySuppDef_48, Finset.sum_mul]
        _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hn
        _ = X ^ (a + a * b) := by rw [pow_add]

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
