import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology Metric

namespace aux_sym_5167.aux_sym_7962.AuxNs896
private lemma complex_eventually_le_of_analytic_lem_2 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (aux_sym_8036 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) : ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      |Real.log (‖f s‖ ^ 2) - (analyticOrderNatAt f 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    obtain ⟨s, hs0, hs⟩ := ((analyticOrderAt_eq_top.1 h).filter_mono nhdsWithin_le_nhds |>.and aux_sym_8036).exists
    exact hs hs0
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff htop).1 rfl
  have hcont : ContinuousAt (fun s => Real.log (‖g s‖ ^ 2)) 0 :=
    (hg.continuousAt.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hg0))
  have h1 := Metric.tendsto_nhds.1 hcont.tendsto 1 one_pos
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  refine ⟨|Real.log (‖g 0‖ ^ 2)| + 1, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (h1.and (h2.and hfg)), self_mem_nhdsWithin] with s ⟨hs1, aux_sym_4074, h_step_49251⟩ hs0
  have h_step_52723 : s ≠ 0 := hs0
  have hnorm : ‖f s‖ ^ 2 = (‖s‖ ^ 2) ^ analyticOrderNatAt f 0 * ‖g s‖ ^ 2 := by
    rw [h_step_49251, sub_zero, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hnorm, Real.log_mul (pow_ne_zero _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h_step_52723)))
    (pow_ne_zero 2 (norm_ne_zero_iff.2 aux_sym_4074)), Real.log_pow, add_sub_cancel_left]
  rw [Real.dist_eq] at hs1
  have := abs_sub_abs_le_abs_sub (Real.log (‖g s‖ ^ 2)) (Real.log (‖g 0‖ ^ 2))
  linarith

theorem aux_lem_18989 : auxDef_12149 := by
  intro aux_sym_8186 aux_sym_6718 n X _ U T θ a ζ hU hT hθ hζ
  obtain ⟨h_step_6588, -, h_step_28913, h_step_47313, h_step_35192⟩ := hT
  obtain ⟨hVs, -, ⟨h, -, h_step_54887, -⟩, aux_sym_3024, -⟩ := h_step_6588
  obtain ⟨h_step_29215, -, h_step_34431⟩ := hζ
  have h_step_39142 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _ |>.comp h_step_29215
  have h_step_42071 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s := h_step_29215.eventually_analyticAt.mono fun s hs => hs.continuousAt
  have h_step_2269 : T.V.auxDef_9398 (T.ι ∘ ζ) := by
    refine ⟨?_, fun i => ?_⟩
    · filter_upwards [h_step_34431, nhdsWithin_le_nhds h_step_42071] with s hs aux_sym_9897
      exact ⟨(h_step_47313.continuousAt (h_step_28913.mem_nhds hs)).comp aux_sym_9897, (h_step_35192 _ hs).1⟩
    · refine (h_step_39142 i).meromorphicAt.congr ?_
      filter_upwards [h_step_34431] with s hs
      simp [(h_step_35192 _ hs).2]
  have h_step_38991 : T.V.Ω ⊆ U.Ω := fun x hx => by rw [h_step_54887] at hx; exact hx.1
  have h_step_48057 := (aux_sym_6718 n X T.V hVs).1 _ h_step_2269
  refine ⟨⟨h_step_2269.1.mono fun s hs => ⟨hs.1, h_step_38991 hs.2⟩, fun i => ?_⟩, ?_⟩
  · have h_step_14736 : U.AuxNs3221 fun x => U.p x i := by
      simpa using (aux_sym_8186.aux_sym_11016 n X U hU.1).1 (MvPolynomial.X i)
    exact h_step_48057.1 _ (aux_sym_3024 _ h_step_14736)
  · obtain ⟨C, hC⟩ := hθ
    have aux_sym_8200 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∏ i, ζ s i ^ a i ≠ 0 :=
      h_step_34431.mono fun s hs h0 => (hC _ hs).1 (by simp [h0])
    have hB : ∀ i, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (a i : ℝ) *
        |Real.log (‖ζ s i‖ ^ 2) - (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)| ≤ B := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with h0 | hpos
      · exact ⟨0, Eventually.of_forall fun s => by simp [h0]⟩
      · obtain ⟨B, hB⟩ := complex_eventually_le_of_analytic_lem_2 (h_step_39142 i)
          (aux_sym_8200.mono fun s hs h0 => hs (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0, hpos.ne'])))
        exact ⟨a i * B, hB.mono fun s hs => mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)⟩
    choose B hB using hB
    refine ⟨C + ∑ i, B i, ?_⟩
    filter_upwards [h_step_34431, aux_sym_8200, eventually_all.2 hB] with s hs hp hb
    have hθs := (hC _ hs).2
    have aux_sym_5417 : Real.log (‖(∏ i, ζ s i ^ a i)⁻¹‖ ^ 2) = -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2) := by
      rw [norm_inv, inv_pow, Real.log_inv, norm_prod, ← Finset.prod_pow, Real.log_prod]
      · exact congrArg _ (Finset.sum_congr rfl fun i _ => by
          rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.log_pow])
      · exact fun i _ => pow_ne_zero 2 (norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hp i (Finset.mem_univ i)))
    simp only [aux_sym_5417] at hθs
    have key : θ ((T.ι ∘ ζ) s) - (-∑ i, (a i : ℝ) * (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ)) *
        Real.log (‖s‖ ^ 2) = (θ (T.ι (ζ s)) - -∑ i, (a i : ℝ) * Real.log (‖ζ s i‖ ^ 2)) -
          ∑ i, (a i : ℝ) * (Real.log (‖ζ s i‖ ^ 2) -
            (analyticOrderNatAt (fun s => ζ s i) 0 : ℝ) * Real.log (‖s‖ ^ 2)) := by
      simp only [Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, mul_assoc]
      ring
    push_cast
    rw [key]
    refine (abs_sub _ _).trans (add_le_add hθs ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [abs_mul, Nat.abs_cast]
    exact hb i

end aux_sym_5167.aux_sym_7962.AuxNs896
