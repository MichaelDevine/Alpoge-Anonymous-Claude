import Proofs.NumberField.NumberFieldPlaceMatrixDefs3

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946
open scoped Classical

theorem aux_lem_17146 : auxDef_10468 := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * aux_sym_225 l + χ * (P.aux_sym_5212 l - Real.log (l (n : F))) with hφ
  have h_step_5122 := L.aux_sym_654 F P
  have aux_sym_5417 := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * aux_sym_225 l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.aux_sym_5212 l - Real.log (l (n : F))).Finite := by
    refine (h_step_5122.1.union aux_sym_5417.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have h_step_21211 : (Function.support fun l : FinitePlace F =>
      χ * (P.aux_sym_5212 l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have h_step_16012 : (Function.support φ).Finite := by
    refine (hRs.union h_step_21211).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v aux_sym_6589
      simp only [Function.mem_support, hyf] at aux_sym_6589
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact aux_sym_6589 (by rw [h0, mul_zero])
    exact (h_step_16012.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * aux_sym_225 l) +
        χ * (∑ᶠ l, P.aux_sym_5212 l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs h_step_21211, ← mul_finsum, finsum_sub_distrib h_step_5122.1 aux_sym_5417.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * aux_sym_225 l) +
        χ * (aux_decl_142 F + finrank ℚ F * Real.log n) := by
      rw [hsum, aux_sym_5417.2]
      have := h_step_5122.2
      have : χ * (∑ᶠ l, P.aux_sym_5212 l) ≤ χ * aux_decl_142 F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have aux_sym_6822 := D.aux_sym_5018 φ h_step_16012
    have h_step_23571 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h_step_9963 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff h_step_23571.ne', mul_comm, ← aux_sym_6822]
      simp only [hyf]
    unfold Ext.aux_sym_134
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * aux_sym_225 l) + χ * aux_decl_142 F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ h_step_23571]
      have h2 := mul_le_mul_of_nonneg_left hle h_step_9963
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * aux_sym_225 l) + χ * aux_decl_142 F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * aux_sym_225 l) + χ * (aux_decl_142 F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end aux_sym_5167.AuxNs6225.AuxNs9
