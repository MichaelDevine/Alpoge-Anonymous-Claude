module

public import Proofs.NumberField.NumberFieldFinrankLog29

public section

namespace AuxNs3019.AuxNs4487

open NumberField Module MvPolynomial AuxNs3019.aux_sym_2892 aux_sym_5167.V.aux_sym_7037

private lemma coeff_sum_eq_of_mvpoly_lem_51 {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private lemma coeff_sum_le_of_mvpoly_lem_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← coeff_sum_eq_of_mvpoly_lem_51 P (Finset.subset_union_left (s₂ := Q.support)),
    ← coeff_sum_eq_of_mvpoly_lem_51 Q (Finset.subset_union_right (s₁ := P.support)),
    ← coeff_sum_eq_of_mvpoly_lem_51 (P + Q) support_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma mvpoly_coeff_eq_lem_18 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  simp [support_X, coeff_X]

private lemma coeff_sum_eq_of_mvpoly_lem_6 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (-P).support, ((-P).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  simp [support_neg]

private abbrev auxDef_6765 (M : ℕ) : Type :=
  ((Fin M ⊕ Fin M) ⊕ (Fin M × Fin M ⊕ Fin M × Fin M)) ⊕ Unit ⊕ Fin M

private noncomputable def mvpolyDef_68 {M : ℕ} (a : Fin M) : MvPolynomial (auxDef_6765 M) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) + X (.inl (.inl (.inl a)))

private lemma aux_lem_13649 {M g : ℕ} (hg : 2 ≤ g) (a : Fin M) :
    aux_sym_388 g (mvpolyDef_68 a) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans
      (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_) <;>
      simp only [totalDegree_X] <;> omega
  · calc _ ≤ 3 := by
          refine (coeff_sum_le_of_mvpoly_lem_11 _ _).trans ?_
          rw [sub_eq_add_neg]
          refine (Nat.add_le_add_right (coeff_sum_le_of_mvpoly_lem_11 _ _) _).trans ?_
          simp only [coeff_sum_eq_of_mvpoly_lem_6, mvpoly_coeff_eq_lem_18]
          norm_num
      _ ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

private lemma aux_sym_6758 {K : Type} [Field K] {M : ℕ} (e e' : Fin M → K) (x : K) :
    auxDef_11051 mvpolyDef_68 (auxDef_2665 e e') (auxDef_10120 e x) fun _ _ => 1 := by
  refine ⟨fun a => ?_, ?_, fun _ _ => by simp, fun _ a => ?_⟩
  · simp [mvpolyDef_68, auxDef_2665, auxDef_10120]
  · convert one_ne_zero (α := K)
    convert Matrix.det_one (n := Fin M) (R := K)
    ext i j
    simp [mvpolyDef_68, pderiv_X, Pi.single_apply, Matrix.one_apply]
  · simp [mvpolyDef_68, pderiv_X, Pi.single_apply]

private lemma eval_ne_zero_lem_2 {K : Type} [Field K] {N : ℕ} {S : Set K}
    (hS : (N : ℕ∞) < S.encard) (H : MvPolynomial Unit K) (hH : H ≠ 0) (aux_sym_8921 : H.totalDegree ≤ N) :
    ∃ x ∈ S, eval (fun _ => x) H ≠ 0 := by
  obtain ⟨S', h_step_2981, hS'⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hS)
  have hfin : S'.Finite := Set.finite_of_encard_eq_coe hS'
  by_contra! h
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => hfin.toFinset) (fun _ => ?_)
    fun y hy => ?_)
  · have hcard : hfin.toFinset.card = N + 1 := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.Finite.encard_eq_coe_toFinset_card, hS']
      rfl
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H _).trans aux_sym_8921)
  · have hy' : y = fun _ => y () := funext fun _ => rfl
    rw [hy']
    exact h _ (h_step_2981 ((Set.Finite.mem_toFinset hfin).mp (hy ())))

theorem aux_lem_18780 : auxDef_4734 := by
  intro G g M K _ _ e e' T hG hg hK hT
  classical
  set S := T \ Set.range e with h_step_38171
  have hrange : (Set.range e).encard ≤ M := by
    have : Set.range e = ((Finset.univ.image e : Finset K) : Set K) := by simp
    rw [this, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact Finset.card_image_le.trans (by simp)
  have hS : ((G g : ℕ) : ℕ∞) < S.encard := by
    by_contra! h
    have : T.encard ≤ ((G g + M : ℕ) : ℕ∞) := by
      calc T.encard ≤ (S ∪ Set.range e).encard := Set.encard_le_encard (by simp [h_step_38171])
        _ ≤ S.encard + (Set.range e).encard := Set.encard_union_le _ _
        _ ≤ _ := by push_cast; exact add_le_add h hrange
    exact absurd hT (not_lt.mpr this)
  obtain ⟨p, hp, h_step_41736⟩ := hG g _ Unit (Fin M) mvpolyDef_68
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
        nlinarith)
    (fun a => aux_lem_13649 (by nlinarith) a) K hK (auxDef_2665 e e')
    ((fun x => (auxDef_10120 e x, fun _ _ => (1 : K))) '' S)
    (by rintro _ ⟨x, _, rfl⟩; exact aux_sym_6758 e e' x)
    (fun H hH aux_sym_8921 => by
      obtain ⟨x, hx, aux_sym_8036⟩ := eval_ne_zero_lem_2 hS H hH aux_sym_8921
      exact ⟨_, ⟨x, hx, rfl⟩, aux_sym_8036⟩)
  obtain ⟨x, ⟨h_step_14262, hxe⟩, rfl⟩ := hp
  exact ⟨x, h_step_14262, fun a h => hxe ⟨a, h.symm⟩, h_step_41736⟩

end AuxNs3019.AuxNs4487
