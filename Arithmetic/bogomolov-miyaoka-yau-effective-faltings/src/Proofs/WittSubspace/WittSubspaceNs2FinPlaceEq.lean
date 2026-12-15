import Proofs.WittSubspace.WittSubspaceNs2FinPlaceDet

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

theorem fin_place_eq_lem_20 : IsWittSubspaceEqPred1186 := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * val_iff_lem_8 l + χ * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l (n : F))) with hφ
  have h_sum_eq_zero_hyp := L.sumDef_50 F P
  have diff_on_diff_exists_lem_8 := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * val_iff_lem_8 l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.matrix_linear_ne_zero_lem_412 l - Real.log (l (n : F))).Finite := by
    refine (h_sum_eq_zero_hyp.1.union diff_on_diff_exists_lem_8.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have h_step_hyp_23934 : (Function.support fun l : FinitePlace F =>
      χ * (P.matrix_linear_ne_zero_lem_412 l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have h_ne_zero_hyp_570 : (Function.support φ).Finite := by
    refine (hRs.union h_step_hyp_23934).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v core_arithmetic_eq_lem_15176
      simp only [Function.mem_support, hyf] at core_arithmetic_eq_lem_15176
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact core_arithmetic_eq_lem_15176 (by rw [h0, mul_zero])
    exact (h_ne_zero_hyp_570.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) +
        χ * (∑ᶠ l, P.matrix_linear_ne_zero_lem_412 l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs h_step_hyp_23934, ← mul_finsum, finsum_sub_distrib h_sum_eq_zero_hyp.1 diff_on_diff_exists_lem_8.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) +
        χ * (IsSumLtPred F + finrank ℚ F * Real.log n) := by
      rw [hsum, diff_on_diff_exists_lem_8.2]
      have := h_sum_eq_zero_hyp.2
      have : χ * (∑ᶠ l, P.matrix_linear_ne_zero_lem_412 l) ≤ χ * IsSumLtPred F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have matrix_eq_lem_1888 := D.finrank_sum_eq_of_fin_place_lem φ h_ne_zero_hyp_570
    have h_eq_hyp_4166 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h_finrank_lt_hyp_2 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff h_eq_hyp_4166.ne', mul_comm, ← matrix_eq_lem_1888]
      simp only [hyf]
    unfold Ext.matrix_linear_eq_lem_60
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) + χ * IsSumLtPred F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ h_eq_hyp_4166]
      have h2 := mul_le_mul_of_nonneg_left hle h_finrank_lt_hyp_2
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) + χ * IsSumLtPred F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * val_iff_lem_8 l) + χ * (IsSumLtPred F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end Arithmetic2.Parshin.WittSubspaceNs2
