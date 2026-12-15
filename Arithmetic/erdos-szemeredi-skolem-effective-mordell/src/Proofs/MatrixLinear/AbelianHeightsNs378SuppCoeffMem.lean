module

public import Proofs.AbelianHeights.AbelianHeightsNs378AbelianHeights306

public section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module MvPolynomial Corollaries.CoreArithmeticNs1128 Arithmetic2.V.EffectiveForm

private lemma supp_coeff_mem_of_mvpoly_poly_lem_120 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private lemma supp_coeff_le_of_mvpoly_poly_lem_50 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← supp_coeff_mem_of_mvpoly_poly_lem_120 P (Finset.subset_union_left (s₂ := Q.support)),
    ← supp_coeff_mem_of_mvpoly_poly_lem_120 Q (Finset.subset_union_right (s₁ := P.support)),
    ← supp_coeff_mem_of_mvpoly_poly_lem_120 (P + Q) support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma mvpoly_poly_supp_mem_lem_22 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  simp [support_X, coeff_X]

private lemma supp_coeff_mem_of_mvpoly_poly_lem_14 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private abbrev MvpolyPolyStruct180 (M : ℕ) : Type :=
  ((Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M)) ⊕ Unit ⊕ Fin M

private noncomputable def IsMvpolyPolyLePred18 {M : ℕ} (a : Fin M) : MvPolynomial (MvpolyPolyStruct180 M) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) + X (.inl (.inl (.inl a)))

private lemma matrix_linear_prop_lem_982 {M g : ℕ} (hg : 2 ≤ g) (a : Fin M) :
    Bounded2 g (IsMvpolyPolyLePred18 a) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_) <;>
      simp only [totalDegree_X] <;> omega
  · calc _ ≤ 3 := by
          refine (supp_coeff_le_of_mvpoly_poly_lem_50 _ _).trans ?_
          rw [sub_eq_add_neg]
          refine (Nat.add_le_add_right (supp_coeff_le_of_mvpoly_poly_lem_50 _ _) _).trans ?_
          simp only [supp_coeff_mem_of_mvpoly_poly_lem_14, mvpoly_poly_supp_mem_lem_22]
          norm_num
      _ ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private lemma matrix_linear_eq_lem_8554 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) (x : K) :
    IsMatrixLinearEqZeroPred40 IsMvpolyPolyLePred18 (abelianHeightsDef_186 e e') (coreArithmeticDef_2142 e x) fun _ _ => 1 := by
  refine ⟨fun a => ?_, ?_, fun _ _ => by simp, fun _ a => ?_⟩
  · simp [IsMvpolyPolyLePred18, abelianHeightsDef_186, coreArithmeticDef_2142]
  · convert one_ne_zero (α := K)
    convert Matrix.det_one (n := Fin M) (R := K)
    ext i j
    simp [IsMvpolyPolyLePred18, pderiv_X, Pi.single_apply, Matrix.one_apply]
  · simp [IsMvpolyPolyLePred18, pderiv_X, Pi.single_apply]

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 {K : Type} [Field K] {N : ℕ} {S : Set K}
    (hS : (N : ℕ∞) < S.encard) (H : MvPolynomial Unit K) (hH : H ≠ 0) (IsPolyCoeffNatDegLePred6 : H.totalDegree ≤ N) :
    ∃ x ∈ S, eval (fun _ => x) H ≠ 0 := by
  obtain ⟨S', h_subset_hyp_10, hS'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
  have hfin : S'.Finite := Set.finite_of_encard_eq_coe hS'
  by_contra! h
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => hfin.toFinset) (fun _ => ?_)
    fun y hy => ?_)
  · have hcard : hfin.toFinset.card = N + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.Finite.encard_eq_coe_toFinset_card, hS']
      rfl
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H _).trans IsPolyCoeffNatDegLePred6)
  · have hy' : y = fun _ => y () := funext fun _ => rfl
    rw [hy']
    exact h _ (h_subset_hyp_10 ((Set.Finite.mem_toFinset hfin).mp (hy ())))

theorem matrix_linear_eq_lem_7972 : IsPolynomialRingsExistsPred158 := by
  intro G g M K _ _ e e' T hG hg hK hT
  classical
  set S := T \ Set.range e with h_step_hyp_43226
  have hrange : (Set.range e).encard ≤ M := by
    have : Set.range e = ((Finset.univ.image e : Finset K) : Set K) := by simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (by simp)
  have hS : ((G g : ℕ) : ℕ∞) < S.encard := by
    by_contra! h
    have : T.encard ≤ ((G g + M : ℕ) : ℕ∞) := by
      calc T.encard ≤ (S ∪ Set.range e).encard := Set.encard_le_encard (by simp [h_step_hyp_43226])
        _ ≤ S.encard + (Set.range e).encard := Set.encard_union_le _ _
        _ ≤ _ := by push_cast; exact add_le_add h hrange
    exact absurd hT (not_lt.mpr this)
  obtain ⟨p, hp, h_step_hyp_47216⟩ := hG g _ Unit (Fin M) IsMvpolyPolyLePred18
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
        nlinarith)
    (fun a => matrix_linear_prop_lem_982 (by nlinarith) a) K hK (abelianHeightsDef_186 e e')
    ((fun x => (coreArithmeticDef_2142 e x, fun _ _ => (1 : K))) '' S)
    (by rintro _ ⟨x, _, rfl⟩; exact matrix_linear_eq_lem_8554 e e' x)
    (fun H hH IsPolyCoeffNatDegLePred6 => by
      obtain ⟨x, hx, coeff_ne_zero_of_val_lem⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hS H hH IsPolyCoeffNatDegLePred6
      exact ⟨_, ⟨x, hx, rfl⟩, coeff_ne_zero_of_val_lem⟩)
  obtain ⟨x, ⟨h_step_hyp_16180, hxe⟩, rfl⟩ := hp
  exact ⟨x, h_step_hyp_16180, fun a h => hxe ⟨a, h.symm⟩, h_step_hyp_47216⟩

end Corollaries.AbelianHeightsNs378
