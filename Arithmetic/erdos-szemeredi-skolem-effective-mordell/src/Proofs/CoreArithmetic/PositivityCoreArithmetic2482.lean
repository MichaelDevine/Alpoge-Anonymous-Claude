import Proofs.CoreArithmetic.PositivityInjNeZero

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

theorem core_arithmetic_prop_lem_2482 {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : ClassDichotomyEffective P) : ClassDichotomyEffective P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem core_arithmetic_prop_lem_1346 {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : dominantDegree β Q = 0) : IsStableClass β Q ∨ IsOscillatingClass β Q := by
  by_cases hL : ∃ m, dominantLead β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have IsPolyCoeffNatDegLePred6 : ∀ i ∈ dominantIndices β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ dominantDegree β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have core_arithmetic_le_lem_6836 : dominantPart β Q x m = dominantLead β Q m := by
      unfold dominantPart dominantLead
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, IsPolyCoeffNatDegLePred6 i hi]
      simp
    rw [core_arithmetic_le_lem_6836]
    exact hL m

theorem core_arithmetic_prop_lem_1866 (h_step_hyp_26658 : IsInjNeZeroPred4) (h_step_hyp_16512 : IsNatDegSumExistsPred)
    (h_step_hyp_59682 : IsCoreArithmeticEqPred1128) (hRoot : IsNatDegExistsPred26) (h_step_hyp_16184 : IsNatDegExistsPred4)
    (h_step_hyp_18130 : IsCoreArithmeticEqPred1068) (h_step_hyp_61222 : SignThresholdEffective)
    (h_step_hyp_53414 : IsComputableExistsPred24) (h_step_hyp_28768 : IsComputableExistsPred28) (h_step_hyp_13884 : IsComputableExistsPred208)
    (h_step_hyp_36928 : IsCoreArithmeticEqPred2488) (h_step_hyp_40528 : IsCoreArithmeticEqPred1622)
    (listHeight : IsCoreArithmeticEqPred2154) :
    ClassFormExists ∧ ClassFormCount ∧ SignThresholdEffective ∧ PositivityStableOrOscillating ∧
      PositivitySimpleDominant ∧ PositivityTame ∧ PositivityOrderFive := by
  have h_step_hyp_34926 : IsNatDegSumExistsPred2 := h_step_hyp_59682 h_step_hyp_26658 h_step_hyp_16512
  have h_eq_hyp_3940 : IsCoreArithmeticNePred8 := h_step_hyp_18130 h_step_hyp_34926 hRoot h_step_hyp_16184
  have hT : ClassDichotomyEffective fun _ β Q => IsTameClass β Q := h_step_hyp_36928 h_eq_hyp_3940 h_step_hyp_53414 h_step_hyp_28768 h_step_hyp_13884
  have val_fld_5846 : ClassDichotomyEffective fun _ β Q => IsStableClass β Q ∨ IsOscillatingClass β Q :=
    core_arithmetic_prop_lem_2482 (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have h_step_hyp_56438 : ClassDichotomyEffective fun _ β Q => dominantDegree β Q = 0 :=
    core_arithmetic_prop_lem_2482 (fun _ _ _ h => core_arithmetic_prop_lem_1346 h) val_fld_5846
  refine ⟨?_, ?_, h_step_hyp_61222, ⟨val_fld_5846, h_step_hyp_40528 _ val_fld_5846⟩, h_step_hyp_40528 _ h_step_hyp_56438, ⟨hT, h_step_hyp_40528 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := h_step_hyp_16512 k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (h_step_hyp_34926 k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (h_step_hyp_40528 _ hT).1
    obtain ⟨g, hg, matrix_linear_mem_lem_2216⟩ := (h_step_hyp_40528 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have polynomial_rings_eq_lem_148 : ClassesSatisfy (fun _ β Q => IsTameClass β Q) a.length (listRecurrence a init) := by
      intro r hr s β Q sumDef_264 _
      right; right; left
      have hc := (h_step_hyp_34926 _ _ _ _ (listHeight a init hl) r hr s β Q sumDef_264).1
      have hsub : dominantCount β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold dominantCount dominantIndices
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl polynomial_rings_eq_lem_148, matrix_linear_mem_lem_2216 a init hl polynomial_rings_eq_lem_148⟩

end Arithmetic2.Roth.Positivity
