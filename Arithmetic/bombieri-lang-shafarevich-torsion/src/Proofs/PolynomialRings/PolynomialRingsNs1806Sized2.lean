module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySuppPart2
public import Proofs.PolynomialRings.Sized2CoeffAbsMem
public import Proofs.PolynomialRings.Sized2CoeffAbsMemPart2
public import Proofs.PolynomialRings.Sized2MvpolyPolyEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806
open Polynomial Arithmetic2.V.EffectiveForm
open Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2 (IsMvpolyPolySuppLePred22 supp_coeff_sum_mem_lem_44 supp_subset_lem_44)

variable {σ : Type}

def Sized2 (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, Bounded2 b (F.coeff k)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_220 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 b P) (hb : b ≤ b') : Bounded2 b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem mvpoly_poly_eq_lem_798 (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_644 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := supp_subset_lem_44 P Q
  have hP2 : IsMvpolyPolySuppLePred22 P ≤ 2 ^ b := hP.2
  have h_le_hyp_5894 : IsMvpolyPolySuppLePred22 Q ≤ 2 ^ b := hQ.2
  show IsMvpolyPolySuppLePred22 (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem mvpoly_poly_supp_eq_lem_30 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Bounded2 b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem polynomial_rings_prop_of_mvpoly_poly_lem_20 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q) :
    Bounded2 (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_644 hP (mvpoly_poly_supp_eq_lem_30 hQ)

theorem matrix_linear_prop_of_mvpoly_poly_lem_318 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b' Q) :
    Bounded2 (b + b') (P * Q) :=
  Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.PolynomialRingsNs1716.polynomial_rings_prop_of_mvpoly_poly_lem_300 supp_coeff_sum_mem_lem_44 hP hQ

theorem card_sum_mem_of_mvpoly_poly_lem_24 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded2 b (f i)) :
    Bounded2 (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_798 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_220 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact polynomial_rings_prop_of_mvpoly_poly_lem_644 h2 h1

theorem polynomial_rings_prop_lem_1226 {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : Sized2 d b F) (hd : d ≤ d') (hb : b ≤ b') :
    Sized2 d' b' F := ⟨h.1.trans hd, fun k => polynomial_rings_prop_of_mvpoly_poly_lem_220 (h.2 k) hb⟩

theorem poly_prop_of_mvpoly_lem_16 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Sized2 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact mvpoly_poly_eq_lem_798 b

theorem mvpoly_poly_coeff_eq_lem_124 (b : ℕ) : Sized2 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact mvpoly_poly_eq_lem_798 b

theorem polynomial_rings_prop_of_mvpoly_poly_lem_552 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d b G) :
    Sized2 d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact polynomial_rings_prop_of_mvpoly_poly_lem_644 (hF.2 k) (hG.2 k)⟩

theorem mvpoly_poly_coeff_eq_lem_168 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) : Sized2 d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact mvpoly_poly_supp_eq_lem_30 (hF.2 k)⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_156 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d b G) :
    Sized2 d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_552 hF (mvpoly_poly_coeff_eq_lem_168 hG)

theorem card_sum_mem_of_mvpoly_poly_lem_2 {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, Sized2 d b (f i)) : Sized2 d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact card_sum_mem_of_mvpoly_poly_lem_24 s _ fun i hi => (hf i hi).2 k

theorem polynomial_rings_prop_of_mvpoly_poly_lem_874 {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (hG : Sized2 d' b' G) :
    Sized2 (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : Bounded2 (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    card_sum_mem_of_mvpoly_poly_lem_24 _ _ fun x _ => matrix_linear_prop_of_mvpoly_poly_lem_318 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine polynomial_rings_prop_of_mvpoly_poly_lem_220 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_146 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) (k : ℕ) :
    Sized2 (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2.PolynomialRingsNs1716.mvpoly_poly_eq_lem_34
    · exact mvpoly_poly_eq_lem_798 0
  | succ k ih =>
    rw [pow_succ]
    refine polynomial_rings_prop_lem_1226 (polynomial_rings_prop_of_mvpoly_poly_lem_874 ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem deriv_prop_of_mvpoly_poly_lem_20 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : Sized2 d b F) :
    Sized2 d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : IsMvpolyPolySuppLePred22 (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show IsMvpolyPolySuppLePred22 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : IsMvpolyPolySuppLePred22 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * IsMvpolyPolySuppLePred22 (F.coeff (k + 1)) := by
        unfold IsMvpolyPolySuppLePred22
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have core_arithmetic_eq_lem_1694 : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * IsMvpolyPolySuppLePred22 (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul core_arithmetic_eq_lem_1694 h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact mvpoly_poly_eq_lem_798 _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_464 {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : Sized2 d g W)
    (hF : Sized2 D b F) : Sized2 d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have h_abs_hyp_36 : ∀ k ∈ Finset.range (D + 1), Sized2 d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases val_fld_3716 : W = 1
      · subst val_fld_3716; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.nat_deg_le_lem_166 σ g k W hW (fun i => hWs.2 i) j
      refine polynomial_rings_prop_of_mvpoly_poly_lem_220 (matrix_linear_prop_of_mvpoly_poly_lem_318 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := card_sum_mem_of_mvpoly_poly_lem_2 _ _ h_abs_hyp_36
  rw [Finset.card_range] at this
  exact polynomial_rings_prop_lem_1226 this le_rfl (by omega)

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs1806
