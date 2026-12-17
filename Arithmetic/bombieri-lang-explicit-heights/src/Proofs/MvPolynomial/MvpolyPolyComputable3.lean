import Proofs.Derivation.DerivationMvpolyPoly53

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 AuxNs6314 AuxNs5005

theorem aux_lem_32013 : AuxNs5005 := by
  intro hC hB h_step_41877 hE
  obtain ⟨E, h_step_7328, h_step_47734⟩ := h_step_41877.enumerate
  obtain ⟨t, htc, aux_sym_1270⟩ := hE.aux_sym_6779 (β := AuxNs44)
  have hn : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 * q.2 + q.1.2 + 1 :=
    aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.add (aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.pow (Computable.const 2) Computable.snd) Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.const 1)
  refine ⟨fun q => t (E (2 ^ q.2 * q.2 + q.1.2 + 1), q.1.1),
    htc.comp ((h_step_7328.comp hn).pair (Computable.fst.comp Computable.fst)), ?_⟩
  intro s N T x hT hD
  by_cases hnd : T.Nodup
  swap
  · exact Or.inl (of_complex_list_lem_6 s x hnd)
  have hF : ∀ i, i < N → ∃ F : MvPolynomial (Fin (T.length + 1)) ℤ, F ≠ 0 ∧ aux_sym_388 s F ∧
      aeval ((fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length) F = 0 := by
    intro i hi
    obtain ⟨F, h0, hb, hz⟩ := hD (i :: T) rfl fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [hi, hT j hj]
    exact ⟨F, h0, hb, by rw [← aux_lem_22775]; exact hz⟩
  choose! F hF0 h_step_9688 h_step_9177 using hF
  have hPb : ∀ i < N, AuxNs4315 s (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))) :=
    fun i hi => of_mvpoly_option_lem_13 hB (aux_sym_10023 hB (h_step_9688 i hi) _)
  have hP0 : ∀ i < N, optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i)) ≠ 0 := by
    intro i hi h
    apply hF0 i hi
    have h1 := (optionEquivLeft ℤ (Fin T.length)).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  have aux_sym_5102 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom).eval (x i) = 0 := fun i hi => by
    rw [← aeval_eval_of_mvpoly_lem_12, aeval_rename]
    exact h_step_9177 i hi
  by_cases aux_sym_3246 : ∀ i < N, aeval (fun l => x (T.get l))
      (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).leadingCoeff ≠ 0
  swap
  · simp only [not_forall, not_not, exists_prop] at aux_sym_3246
    obtain ⟨i, hi, hz⟩ := aux_sym_3246
    exact Or.inl ⟨_, Polynomial.leadingCoeff_ne_zero.2 (hP0 i hi),
      aux_sym_6714 hB ((Nat.le_add_left s (s * s)).trans (Nat.le_succ _)) ((hPb i hi).2 _), hz⟩
  refine Or.inr ⟨hnd, ?_⟩
  have hp0 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom) ≠ 0 := fun i hi h => aux_sym_3246 i hi (by
    have h1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval fun l => x (T.get l)).toRingHom (aux_sym_3246 i hi)
    rw [h, Polynomial.leadingCoeff_zero] at h1
    exact h1.symm)
  have h_step_10939 : ∀ i, i < N → ∃ c ∈ E (2 ^ s * s + T.length + 1), AuxNs1551 c (x i) (aux_sym_357 T x) := by
    intro i hi
    obtain ⟨k, hk, aux_sym_6142, aux_sym_6640⟩ := poly_eval_ne_zero_of_complex_lem (hp0 i hi) (aux_sym_5102 i hi)
    have aux_sym_1427 : k ≤ s := by
      have := (Polynomial.natDegree_map_le (f := (aeval fun l => x (T.get l)).toRingHom)).trans (hPb i hi).1
      omega
    have hH : aux_sym_388 (2 ^ s * s + T.length + 1) (rename (_root_.finSuccEquiv T.length).symm
        ((pderiv none)^[k] (rename (_root_.finSuccEquiv T.length) (F i)))) :=
      aux_sym_6714 hB ((Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) aux_sym_1427)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
        (aux_sym_10023 hB (mvpoly_lem_109 hB none k (aux_sym_10023 hB (h_step_9688 i hi) _)) _)
    obtain ⟨c, h_step_34580, h_step_8070⟩ := h_step_47734 _ (T.length + 1) (Nat.add_le_add_right (Nat.le_add_left _ _) 1) _ hH
    have h0 : ∀ H : MvPolynomial (Fin (T.length + 1)) ℤ,
        pderiv 0 (rename Fin.val H) = rename Fin.val (pderiv 0 H) := fun H => by
      simpa using pderiv_rename Fin.val_injective (0 : Fin (T.length + 1)) H
    have h_step_51736 : ∀ D : MvPolynomial (Option (Fin T.length)) ℤ,
        pderiv 0 (rename (_root_.finSuccEquiv T.length).symm D) =
          rename (_root_.finSuccEquiv T.length).symm (pderiv none D) := fun D => by
      simpa using pderiv_rename (_root_.finSuccEquiv T.length).symm.injective none D
    refine ⟨c, h_step_34580, ?_, ?_⟩
    · rw [aeval_eq_lem_120 hC, h_step_8070, aeval_rename, aeval_rename, of_complex_list_lem_2, aeval_eval_of_mvpoly_lem_12,
        mvpoly_poly_eq_of_option_lem_2, ← Polynomial.iterate_derivative_map]
      exact aux_sym_6142
    · rw [aeval_eq_lem_120 hC, mvpoly_eq_lem_98 hC, h_step_8070, h0, aeval_rename, h_step_51736, aeval_rename, of_complex_list_lem_2, aeval_eval_of_mvpoly_lem_12,
        ← Function.iterate_succ_apply' (pderiv none), mvpoly_poly_eq_of_option_lem_2,
        ← Polynomial.iterate_derivative_map]
      exact aux_sym_6640
  choose! cd h_step_50321 hcd using h_step_10939
  refine ⟨List.ofFn fun j : Fin N => cd j, (aux_sym_1270 _ _ _).2 ⟨List.length_ofFn, fun b hb => ?_⟩,
    fun i hi => Or.inr ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact h_step_50321 j j.isLt
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hcd i hi

end aux_sym_5167.AuxNs5782
