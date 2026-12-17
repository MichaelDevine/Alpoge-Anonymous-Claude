import Proofs.General.AuxLemmas957
import Proofs.Convex.ConvexPolySubgroupInjective
import Proofs.Polynomial.PolyComplexDerivEq4

noncomputable section

open Set Filter Topology Metric Polynomial Complex
open scoped Real

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

private lemma norm_le_lem_119 {d : ℕ} {c y : Fin d → ℂ} (h : aux_decl_332 c = ∏ i, (X - C (y i)))
    (i : Fin d) : ‖y i‖ ≤ 1 + ∑ j, ‖c j‖ := by
  have aux_sym_5102 : (y i) ^ d + ∑ j : Fin d, c j * (y i) ^ (j : ℕ) = 0 := by
    have := congrArg (eval (y i)) h
    simp only [aux_decl_332, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C,
      eval_prod, eval_sub] at this
    rw [this]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hsum : 0 ≤ ∑ j, ‖c j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hy : ‖y i‖ ≤ 1
  · linarith
  push Not at hy
  have hd : 0 < d := Fin.pos i
  have aux_sym_5406 : ‖y i‖ ^ d ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    have e : (y i) ^ d = -∑ j : Fin d, c j * (y i) ^ (j : ℕ) := eq_neg_of_add_eq_zero_left aux_sym_5102
    rw [← norm_pow, e, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact hy.le
    · omega
  have hpos : 0 < ‖y i‖ ^ (d - 1) := by positivity
  have : ‖y i‖ * ‖y i‖ ^ (d - 1) ≤ (∑ j, ‖c j‖) * ‖y i‖ ^ (d - 1) := by
    rwa [← pow_succ', Nat.sub_add_cancel hd]
  linarith [le_of_mul_le_mul_right this hpos]

theorem aux_lem_20768 : auxDef_6327 := by
  intro h_step_14946 d b hb hsep
  obtain ⟨-, -, ⟨v, aux_sym_6589, h_step_25243⟩, -, -⟩ := h_step_14946 d 0
  have h_step_53521 : ∀ b₁ b₂ : Fin d → ℂ, aux_decl_332 b₁ = aux_decl_332 b₂ → b₁ = b₂ :=
    fun b₁ b₂ h => (h_step_14946 d b₂).2.2.2.1 b₁ h
  have aux_sym_398 : ∀ᶠ s in 𝓝 (0 : ℂ), DifferentiableAt ℂ b s ∧ ‖b s‖ < ‖b 0‖ + 1 ∧
      (s ∈ ({0}ᶜ : Set ℂ) → (aux_decl_332 (b s)).Separable) :=
    (hb.eventually_analyticAt.mono fun s hs => hs.differentiableAt).and
      ((hb.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))).and
        (eventually_nhdsWithin_iff.1 hsep))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
  set Ω : Set ℂ := {w : ℂ | w.re < Real.log r} with h_step_54041
  have h_step_25281 : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have h_step_12014 : Convex ℝ Ω := convex_halfSpace_re_lt _
  have h_step_41053 : ∀ w ∈ Ω, exp w ∈ ball (0 : ℂ) r ∧ exp w ≠ 0 := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.2 hw
      _ = r := Real.exp_log hr
  set c : ℂ → Fin d → ℂ := fun w => b (exp w) with h_step_47321
  have hcd : ∀ w ∈ Ω, DifferentiableAt ℂ c w :=
    fun w hw => (hball _ (h_step_41053 w hw).1).1.comp w differentiableAt_exp
  have h_step_38750 : ∀ w ∈ Ω, (aux_decl_332 (c w)).Separable :=
    fun w hw => (hball _ (h_step_41053 w hw).1).2.2 (h_step_41053 w hw).2
  obtain ⟨F, hFc, hF⟩ := ConvexPolyNs.complex_continuous_eq_of_convex_lem h_step_14946 h_step_12014 h_step_25281
    (fun w hw => (hcd w hw).continuousAt.continuousWithinAt) h_step_38750
  have hinj : ∀ w ∈ Ω, Function.Injective (F w) := by
    intro w hw i j hij
    have hnd := nodup_roots (h_step_38750 w hw)
    have e : Multiset.map (fun i => X - C (F w i)) Finset.univ.val =
        (Multiset.map (F w) Finset.univ.val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [hF w hw, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C] at hnd
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd i (by simp) j (by simp) hij
  have h_step_55963 : ∀ w ∈ Ω, DifferentiableAt ℂ F w := fun w hw =>
    PolyComplexNs9.complex_deriv_of_eventually_lem_6 (hcd w hw) (hFc.continuousAt (h_step_25281.mem_nhds hw))
      (Filter.eventually_of_mem (h_step_25281.mem_nhds hw) fun w' hw' => hF w' hw') (hinj w hw)
  have hshift : ∀ (w : ℂ) (z : ℂ), z.re = 0 → w ∈ Ω → w + z ∈ Ω := by
    intro w z hz hw
    simpa [h_step_54041, hz] using hw
  obtain ⟨σ, hσ⟩ := ConvexPolyNs.eq_of_complex_continuous_lem_2 h_step_12014.isPreconnected hFc
    (G := fun w => F (w + 2 * π * I))
    (hFc.comp (continuousOn_id.add continuousOn_const)
      fun w hw => hshift w _ (by simp) hw) h_step_38750 hF
    (fun w hw => by
      have e : c w = c (w + 2 * π * I) := by simp only [h_step_47321, exp_periodic w]
      rw [e]
      exact hF _ (hshift w _ (by simp) hw))
  set N := Fintype.card (Equiv.Perm (Fin d)) with h_step_50861
  have hN : 0 < N := Fintype.card_pos
  have h_step_6970 : σ ^ N = 1 := pow_card_eq_one
  have h_step_25556 : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (2 * π * I)) = F w ∘ ⇑(σ ^ n) := by
    intro n
    induction n with
    | zero => intro w hw; simp
    | succ n ih =>
      intro w hw
      have hmem : w + n * (2 * π * I) ∈ Ω := hshift w _ (by simp) hw
      have e : w + ((n + 1 : ℕ) : ℂ) * (2 * π * I) = w + n * (2 * π * I) + 2 * π * I := by
        push_cast; ring
      rw [e, hσ _ hmem, ih w hw, pow_succ, Equiv.Perm.coe_mul, Function.comp_assoc]
  have hpos : ∀ n : ℕ, ∀ w ∈ Ω, F (w + n * (N * (2 * π * I))) = F w := by
    intro n w hw
    have := h_step_25556 (n * N) w hw
    rw [pow_mul', h_step_6970, one_pow, Equiv.Perm.coe_one, Function.comp_id] at this
    rw [← this]
    congr 1
    push_cast
    ring
  have hper : ∀ w ∈ Ω, ∀ k : ℤ, w + k * (N * (2 * π * I)) ∈ Ω →
      F (w + k * (N * (2 * π * I))) = F w := by
    intro w hw k hk
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hpos n w hw
    · have := hpos n _ hk
      rw [show w + ((-(n : ℤ) : ℤ) : ℂ) * (N * (2 * π * I)) + n * (N * (2 * π * I)) = w by
        push_cast; ring] at this
      exact this.symm
  set ρ := Real.exp (Real.log r / N) with h_step_44124
  have hρ : 0 < ρ := Real.exp_pos _
  have aux_sym_3331 : (0 : ℝ) < N := by exact_mod_cast hN
  have h_step_54890 : ∀ ℓ : ℂ, ‖exp ℓ‖ < ρ → (N : ℂ) * ℓ ∈ Ω := by
    intro ℓ h
    rw [norm_exp, h_step_44124, Real.exp_lt_exp, lt_div_iff₀ aux_sym_3331] at h
    simp only [h_step_54041, mem_ofPred_eq, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    linarith
  set Y : ℂ → Fin d → ℂ := fun s => F (N * log s) with h_step_47949
  have hY : ∀ (s ℓ : ℂ), exp ℓ = s → ‖s‖ < ρ → Y s = F (N * ℓ) := by
    intro s ℓ hℓ hs
    have hs0 : s ≠ 0 := hℓ ▸ exp_ne_zero ℓ
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (hℓ.trans (exp_log hs0).symm)
    have hmem : (N : ℂ) * log s ∈ Ω := h_step_54890 _ (by rwa [exp_log hs0])
    have h_step_25680 : (N : ℂ) * ℓ ∈ Ω := h_step_54890 _ (by rwa [hℓ])
    rw [hk, show (N : ℂ) * (log s + k * (2 * π * I)) = N * log s + k * (N * (2 * π * I)) by
      ring] at h_step_25680 ⊢
    exact (hper _ hmem k h_step_25680).symm
  have h_step_53363 : DifferentiableOn ℂ Y (ball 0 ρ \ {0}) := by
    rintro s ⟨hs, hs0⟩
    have h_step_52723 : s ≠ 0 := hs0
    apply DifferentiableAt.differentiableWithinAt
    by_cases h_step_16580 : s ∈ slitPlane
    · exact (h_step_55963 _ (h_step_54890 (log s) (by rwa [exp_log h_step_52723, ← mem_ball_zero_iff]))).comp s
        ((differentiableAt_log h_step_16580).const_mul _)
    · have hneg : -s ∈ slitPlane := by
        rw [mem_slitPlane_iff] at h_step_16580 ⊢
        push Not at h_step_16580
        left
        have aux_sym_8919 : s.re ≠ 0 := fun h => h_step_52723 (Complex.ext h h_step_16580.2)
        simp only [neg_re]
        exact neg_pos.2 (lt_of_le_of_ne h_step_16580.1 aux_sym_8919)
      set ℓ : ℂ → ℂ := fun t => log (-t) + π * I with h_step_46911
      have h_step_8691 : ∀ t : ℂ, t ≠ 0 → exp (ℓ t) = t := by
        intro t ht
        simp [h_step_46911, exp_add, exp_log (neg_ne_zero.2 ht), exp_pi_mul_I]
      have heq : (F ∘ fun t => (N : ℂ) * ℓ t) =ᶠ[𝓝 s] Y := by
        filter_upwards [isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht aux_sym_9449
        exact (hY t (ℓ t) (h_step_8691 t aux_sym_9449) (mem_ball_zero_iff.1 ht)).symm
      have hd : DifferentiableAt ℂ (F ∘ fun t => (N : ℂ) * ℓ t) s := by
        refine (h_step_55963 _ (h_step_54890 (ℓ s) ?_)).comp s ?_
        · rw [h_step_8691 s h_step_52723]
          exact mem_ball_zero_iff.1 hs
        · exact (((differentiableAt_log hneg).comp s differentiableAt_id.neg).add_const _).const_mul _
      exact heq.differentiableAt_iff.1 hd
  set M : ℝ := 1 + ∑ _j : Fin d, (‖b 0‖ + 1) with h_step_20107
  have h_step_5484 : ∀ s ∈ ball (0 : ℂ) ρ \ {0}, ‖Y s‖ ≤ M := by
    rintro s ⟨hs, hs0⟩
    have h_step_52723 : s ≠ 0 := hs0
    have hw := h_step_54890 (log s) (by rwa [exp_log h_step_52723, ← mem_ball_zero_iff])
    have h_step_9040 := (hball _ (h_step_41053 _ hw).1).2.1
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (norm_le_lem_119 (hF _ hw) i).trans ?_
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    exact (norm_le_pi_norm (c _) j).trans h_step_9040.le
  set Y' := Function.update Y 0 (limUnder (𝓝[≠] (0 : ℂ)) Y) with h_step_45242
  have h_step_45001 : DifferentiableOn ℂ Y' (ball 0 ρ) :=
    differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ) h_step_53363
      ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact h_step_5484 s hs⟩
  have h_step_49214 : AnalyticAt ℂ Y' 0 := h_step_45001.analyticAt (ball_mem_nhds 0 hρ)
  have aux_sym_8526 : ∀ s ∈ ball (0 : ℂ) ρ, s ≠ 0 → b (s ^ N) = v (Y' s) := by
    intro s hs hs0
    have hw := h_step_54890 (log s) (by rwa [exp_log hs0, ← mem_ball_zero_iff])
    have e1 : Y' s = Y s := Function.update_of_ne hs0 _ _
    have e2 : exp (N * log s) = s ^ N := by rw [exp_nat_mul, exp_log hs0]
    apply h_step_53521
    rw [h_step_25243, e1, h_step_47949, ← e2]
    exact hF _ hw
  have h_step_3469 : ContinuousAt (fun s : ℂ => b (s ^ N)) 0 := by
    exact hb.continuousAt.comp_of_eq (continuous_pow N).continuousAt (zero_pow hN.ne')
  have h_step_3693 : ContinuousAt (fun s => v (Y' s)) 0 :=
    (aux_sym_6589 (Y' 0) (mem_univ _)).continuousAt.comp h_step_49214.continuousAt
  have h0 : b (0 ^ N) = v (Y' 0) := by
    have h_step_33668 : (fun s : ℂ => b (s ^ N)) =ᶠ[𝓝[≠] 0] fun s => v (Y' s) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
        with s hs hs0
      exact aux_sym_8526 s hs hs0
    exact tendsto_nhds_unique ((h_step_3469.tendsto.mono_left nhdsWithin_le_nhds).congr' h_step_33668)
      (h_step_3693.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨N, Y', hN, h_step_49214, ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [h0, h_step_25243]
  · rw [aux_sym_8526 s hs hs0, h_step_25243]

end aux_sym_5167.aux_sym_7962.AuxNs5779
