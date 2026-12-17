import Proofs.MvPolynomial.MvpolyAlgHomPrime3
import Proofs.MvPolynomial.MvpolyPrimeNnrealLe

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_30480 (hf : cardSumDef_12) (aux_sym_6589 : mvpolyCardEvalDef_2) (hs : mvpolyLogCardDef_5) (h_step_11541 : logDef_131) : mvpolyCardDef_3 := by
  intro ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 Q J z ρ u g τ γ aux_sym_5952 hH
  have h_step_15765 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (aux_le_lem_8492 k)) aux_sym_5952
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ aux_sym_17 (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_step_15765
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, h_step_3314⟩ := hf ι φ s k c1 aux_sym_10146 (by omega) aux_sym_6327 g τ γ (fun j f => aux_sym_17 (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, aux_sym_6589 hs h_step_11541 ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 Q J z ρ u g τ γ x aux_sym_5952 ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((h_step_3314 i f).1 hi).2), hA, hG⟩

theorem aux_lem_26246 (h1 : AuxNs335) (h_step_17385 : finrankPrimeFinsetDef) (h1f : primeFinsetDef_6) (h2 : aux_sym_2246) (h_step_12823 : cardDef_119) (h_step_31623 : cardSumDef_12) (h_step_40793 : mvpolyCardEvalDef_2) (h_step_48768 : mvpolyLogCardDef_5) (h_step_256 : AuxNs4347) (h_step_42554 : eval_aux) (h_step_8106 : mvpolyPrimeCardDef_12)
    (h_step_11541 : logDef_131) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), mvpolyPrimeCardDef_13 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327
  obtain ⟨hk, hwf⟩ := h_step_12823 ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327
  refine ⟨finsetListDef_2 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ aux_sym_5952 hH
    obtain ⟨x, hV, hF⟩ := aux_lem_30480 h_step_31623 h_step_40793 h_step_48768 h_step_11541 ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 Q J z ρ u g τ γ aux_sym_5952 hH
    refine ⟨listDef_82 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, aux_sym_5721 (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN aux_sym_4271 hR
    exact h_step_8106 h1 h_step_17385 h1f h2 h_step_256 h_step_42554 h_step_11541 ι κ φ n s k c1 c2 aux_sym_10146 aux_sym_10046 aux_sym_4544 aux_sym_6327 z ρ u g τ γ x p N _ _
      (fun i f => aux_sym_17 (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN aux_sym_4271 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem aux_lem_1347 (h1 : AuxNs335) (h_step_17385 : finrankPrimeFinsetDef) (h1f : primeFinsetDef_6) (h2 : aux_sym_2246) (h_step_12823 : cardDef_119) (h_step_31623 : cardSumDef_12) (h_step_40793 : mvpolyCardEvalDef_2) (h_step_48768 : mvpolyLogCardDef_5) (h_step_256 : AuxNs4347) (h_step_42554 : eval_aux) (h_step_8106 : mvpolyPrimeCardDef_12)
    (h_step_11541 : logDef_131) : cardListDef aux_sym_5464 :=
  aux_lem_32714 (aux_lem_26246 h1 h_step_17385 h1f h2 h_step_12823 h_step_31623 h_step_40793 h_step_48768 h_step_256 h_step_42554 h_step_8106 h_step_11541)

theorem aux_lem_4883 (h1 : AuxNs335) (h_step_17385 : finrankPrimeFinsetDef) (h1f : primeFinsetDef_6) (h2 : aux_sym_2246) (h_step_12823 : cardDef_119) (h_step_31623 : cardSumDef_12) (h_step_40793 : mvpolyCardEvalDef_2) (h_step_48768 : mvpolyLogCardDef_5)
    (h_step_21919 : auxDef_7378) (h_step_13978 : primeCardProdDef_2) (h_step_9522 : mvpolyPrimeAevalDef_6) (h_step_29250 : mvpolyPrimeCardDef_3) (h_step_29671 : mvpolyPrimeCardDef_7) (h_step_52194 : mvpolyPrimeFinsetDef_5) (h_step_42554 : eval_aux) (h_step_8106 : mvpolyPrimeCardDef_12) (h_step_11541 : logDef_131) :
    cardListDef aux_sym_5464 :=
  aux_lem_1347 h1 h_step_17385 h1f h2 h_step_12823 h_step_31623 h_step_40793 h_step_48768 (h_step_21919 h1f h_step_11541 h_step_13978 h_step_9522 h_step_29250 h_step_29671 h_step_52194) h_step_42554 h_step_8106 h_step_11541

end aux_sym_5167.aux_sym_10514
