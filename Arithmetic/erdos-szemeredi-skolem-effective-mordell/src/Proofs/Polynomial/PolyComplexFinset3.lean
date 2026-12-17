import Proofs.NumberField.NumberFieldPolyFinrank11

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem of_poly_complex_lem_24 {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffectiveInternal P) : ClassDichotomyEffectiveInternal P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem of_poly_complex_lem_10 {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : dominantDegree_2 β Q = 0) : IsStableClass2 β Q ∨ IsOscillatingClass2 β Q := by
  by_cases hL : ∃ m, dominantLeadInternal β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have aux_sym_8921 : ∀ i ∈ dominantIndices_2 β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ dominantDegree_2 β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have aux_sym_11019 : dominantPartInternal β Q x m = dominantLeadInternal β Q m := by
      unfold dominantPartInternal dominantLeadInternal
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, aux_sym_8921 i hi]
      simp
    rw [aux_sym_11019]
    exact hL m

theorem aux_lem_15899 (h_step_23585 : polyComplexDef_13) (h_step_14542 : polyComplexSumDef)
    (h_step_52817 : auxDef_5386) (hRoot : polyComplexDef_22) (h_step_14264 : polyComplexDef_6)
    (h_step_16033 : auxDef_5099) (h_step_54171 : SignThresholdEffectiveInternal)
    (h_step_47298 : computableDef_24) (h_step_25417 : computableDef_26) (h_step_12243 : computableDef_176)
    (h_step_32598 : auxDef_11706) (h_step_35789 : polyComplexDef_12)
    (aux_sym_2782 : listDef_73) :
    ClassFormExistsInternal ∧ ClassFormCountInternal ∧ SignThresholdEffectiveInternal ∧ PositivityStableOrOscillatingInternal ∧
      PositivitySimpleDominantInternal ∧ PositivityTameInternal ∧ PositivityOrderFiveInternal := by
  have h_step_30793 : polyComplexSumDef_7 := h_step_52817 h_step_23585 h_step_14542
  have h_step_22293 : polyComplexDef_9 := h_step_16033 h_step_30793 hRoot h_step_14264
  have hT : ClassDichotomyEffectiveInternal fun _ β Q => IsTameClassInternal β Q := h_step_32598 h_step_22293 h_step_47298 h_step_25417 h_step_12243
  have aux_sym_9614 : ClassDichotomyEffectiveInternal fun _ β Q => IsStableClass2 β Q ∨ IsOscillatingClass2 β Q :=
    of_poly_complex_lem_24 (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have h_step_49945 : ClassDichotomyEffectiveInternal fun _ β Q => dominantDegree_2 β Q = 0 :=
    of_poly_complex_lem_24 (fun _ _ _ h => of_poly_complex_lem_10 h) aux_sym_9614
  refine ⟨?_, ?_, h_step_54171, ⟨aux_sym_9614, h_step_35789 _ aux_sym_9614⟩, h_step_35789 _ h_step_49945, ⟨hT, h_step_35789 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := h_step_14542 k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (h_step_30793 k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (h_step_35789 _ hT).1
    obtain ⟨g, hg, aux_sym_8786⟩ := (h_step_35789 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have aux_sym_446 : ClassesSatisfyInternal (fun _ β Q => IsTameClassInternal β Q) a.length (aux_sym_9754 a init) := by
      intro r hr s β Q aux_sym_4336 _
      right; right; left
      have hc := (h_step_30793 _ _ _ _ (aux_sym_2782 a init hl) r hr s β Q aux_sym_4336).1
      have hsub : dominantCount_2 β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantCount_2 dominantIndices_2
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl aux_sym_446, aux_sym_8786 a init hl aux_sym_446⟩

end aux_sym_5167.AuxNs191.AuxNs80
