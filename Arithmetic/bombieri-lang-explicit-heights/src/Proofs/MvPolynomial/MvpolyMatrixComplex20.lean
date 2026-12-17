import Proofs.General.AuxLemmas407

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

private lemma eval_of_mvpoly_lem_13 {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : AuxStruct22 M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : AuxStruct22 M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma eval_eq_lem_43 {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : AuxStruct22 M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [aux_sym_8921]
  ring

private lemma norm_le_lem_319 {N : ℕ} (v : AuxStruct22 N) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h0 : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := by gcongr
    _ = aux_sym_1914 v := Real.sq_sqrt h0

private lemma norm_le_lem_320 {N : ℕ} (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma complex_eq_lem_41 {N : ℕ} (v : AuxStruct22 N) : star v ⬝ᵥ v = (aux_sym_1914 v : ℂ) := by
  unfold aux_sym_1914 dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma aux_lt_lem_989 {N : ℕ} {v : AuxStruct22 N} (aux_sym_6589 : v ≠ 0) : 0 < aux_sym_1914 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp aux_sym_6589
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_eq_of_complex_lem_17 {N : ℕ} (y V : AuxStruct22 N) (c : ℂ) : aux_decl_566 y (c • V) = ‖c‖ ^ 2 * aux_decl_566 y V := by
  have h1 : aux_sym_1914 (c • V) = ‖c‖ ^ 2 * aux_sym_1914 V := by
    unfold aux_sym_1914
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold aux_decl_566
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma deriv_eq_of_complex_nhds_lem (hG : sum_aux_7) {N : ℕ} {X F : ℂ → AuxStruct22 N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (aux_sym_2439 : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    aux_decl_566 (X 0) (deriv X 0) = aux_decl_566 (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) aux_sym_2439

private lemma mvpoly_complex_le_lem_7 (hG : sum_aux_7) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → AuxStruct22 M} (h_step_43943 : DifferentiableAt ℂ G 0) (h_step_41509 : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    aux_decl_566 (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : AuxStruct22 M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * aux_sym_1914 (G 0) /
        aux_sym_1914 (fun l => MvPolynomial.eval (G 0) (b l)) * aux_decl_566 (G 0) (deriv G 0) := by
  set aux_sym_1872 : AuxStruct22 M → AuxStruct22 N := fun v l => MvPolynomial.eval v (b l) with h_step_19789
  set v := G 0 with aux_sym_6589
  set L := fderiv ℂ aux_sym_1872 v with hL
  have aux_sym_6184 : ContDiff ℂ 1 aux_sym_1872 := contDiff_pi.2 fun l => eval_of_mvpoly_lem_13 (b l)
  have h_step_42145 : Differentiable ℂ aux_sym_1872 := aux_sym_6184.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (aux_sym_1914 v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : AuxStruct22 M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have h_step_6257 : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul h_step_43943.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, aux_sym_6589]
    rw [e] at h
    exact h
  have h_step_14620 : HasDerivAt (fun z => aux_sym_1872 (c z • G z)) (L W) 0 := by
    have h1 := (h_step_42145 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) h_step_6257 (by simp [hc, aux_sym_6589])
    exact h1
  have h_step_26548 : (fun z => aux_sym_1872 (c z • G z)) = fun z => c z ^ e • aux_sym_1872 (G z) := by
    funext z l
    simp [h_step_19789, eval_eq_lem_43 (hb l)]
  have h_step_55963 : DifferentiableAt ℂ (fun z => aux_sym_1872 (G z)) 0 := (h_step_42145 _).comp (0 : ℂ) h_step_43943
  have hF0 : aux_sym_1872 (G 0) ≠ 0 := hbG
  have h_step_31760 : aux_decl_566 (aux_sym_1872 (G 0)) (deriv (fun z => aux_sym_1872 (G z)) 0) = aux_decl_566 (aux_sym_1872 (G 0)) (L W) := by
    have := deriv_eq_of_complex_nhds_lem hG (X := fun z => aux_sym_1872 (c z • G z)) (F := fun z => aux_sym_1872 (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq h_step_26548) (hcd.differentiableAt.pow e) (by simp [hc]) h_step_55963 hF0
    rw [← this, h_step_14620.deriv]
    simp [hc]
  have aux_sym_10642 : 0 < aux_sym_1914 v := aux_lt_lem_989 h_step_41509
  have h_step_22770 : 0 < aux_sym_1914 (aux_sym_1872 (G 0)) := aux_lt_lem_989 hF0
  have h_step_6597 : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, complex_eq_lem_41, hκ, smul_eq_mul]
    have : (aux_sym_1914 v : ℂ) ≠ 0 := by exact_mod_cast aux_sym_10642.ne'
    field_simp
    ring
  have h_step_44254 : aux_decl_566 v W = aux_sym_1914 W / aux_sym_1914 v := by
    unfold aux_decl_566
    rw [h_step_6597, norm_zero]
    field_simp
    ring
  have hinv : aux_decl_566 v W = aux_decl_566 v (deriv G 0) := by
    have := (((hG M 0).2 v h_step_41509).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : aux_decl_566 (aux_sym_1872 (G 0)) (L W) ≤ aux_sym_1914 (L W) / aux_sym_1914 (aux_sym_1872 (G 0)) :=
    (((hG N 0).2 (aux_sym_1872 (G 0)) hF0).2 (L W)).2.2.1
  have aux_sym_7648 : aux_sym_1914 (L W) ≤ N * ‖L‖ ^ 2 * aux_sym_1914 W := by
    calc aux_sym_1914 (L W) ≤ N * ‖L W‖ ^ 2 := norm_le_lem_320 _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * aux_sym_1914 W) := by gcongr; exact norm_le_lem_319 W
      _ = N * ‖L‖ ^ 2 * aux_sym_1914 W := by ring
  have h_step_48380 : aux_sym_1914 W = aux_sym_1914 v * aux_decl_566 v (deriv G 0) := by
    rw [← hinv, h_step_44254]; field_simp
  show aux_decl_566 (aux_sym_1872 (G 0)) (deriv (fun z => aux_sym_1872 (G z)) 0) ≤ N * ‖L‖ ^ 2 * aux_sym_1914 v / aux_sym_1914 (aux_sym_1872 (G 0)) * aux_decl_566 v (deriv G 0)
  rw [h_step_31760]
  calc aux_decl_566 (aux_sym_1872 (G 0)) (L W) ≤ aux_sym_1914 (L W) / aux_sym_1914 (aux_sym_1872 (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * aux_sym_1914 W / aux_sym_1914 (aux_sym_1872 (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * aux_sym_1914 v / aux_sym_1914 (aux_sym_1872 (G 0)) * aux_decl_566 v (deriv G 0) := by rw [h_step_48380]; ring

private lemma complex_deriv_eq_lem_3 {M : ℕ} {S : Set (AuxStruct22 M)} (hS : complexDef_118 S) {Y : ℂ → AuxStruct22 M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (h_step_2905 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (h_step_33655 : Y 0 ≠ 0) :
    ∃ (G : ℂ → AuxStruct22 M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have h_step_6070 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have h_step_46113 : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have h_step_15414 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_25994 : ContinuousAt Y 0 := (h_step_46113 0 h_step_15414).continuousAt
  have h_step_9677 : MeromorphicOn Y (ball 0 1) := h_step_46113.meromorphicOn
  have h_step_34386 : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (h_step_9677 0 h_step_15414)]
    exact nhdsWithin_le_nhds (h_step_25994.eventually_ne h_step_33655)
  have h_step_26621 : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    h_step_9677.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected h_step_15414 (h_step_6070 u.2) h_step_34386
  obtain ⟨g, hga, hgne, h_step_31969⟩ := (h_step_9677.mono_set h_step_6070).extract_zeros_poles h_step_26621
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono h_step_6070 (h_step_46113.preimage_zero_mem_codiscreteWithin h_step_33655 h_step_15414
      ⟨⟨0, h_step_15414⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem h_step_31969 hnz
  have h_step_15173 : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have h_step_25586 : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z h_step_25586
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (h_step_6070 h_step_25586))
    filter_upwards [h1, h2, h3] with w hw1 aux_sym_5848 h_step_26305
    refine ⟨?_, h_step_26305⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd aux_sym_5848 hw1
  have h_step_2469 : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have h_step_25586 : z ∈ U := ball_subset_closedBall hz
    have aux_sym_398 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [h_step_15173 z hz] with w ⟨⟨hw1, aux_sym_5848⟩, h_step_26305⟩
      have h_step_35996 : Y w ≠ 0 := aux_sym_5848
      have h_step_6783 : Y w = P w • g w := hw1
      have h_step_5868 : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at h_step_6783
        exact h_step_35996 h_step_6783
      have h_step_2905 : Y w ∈ S := ((h_step_2905 w h_step_26305).resolve_left h_step_35996)
      have : g w = (P w)⁻¹ • Y w := by rw [h_step_6783, smul_smul, inv_mul_cancel₀ h_step_5868, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ h_step_2905 _ (inv_ne_zero h_step_5868))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z h_step_25586).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) aux_sym_398
    exact hmem.resolve_left (hgne ⟨z, h_step_25586⟩)
  have h_step_20435 : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have h_step_1978 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, h_step_20435⟩)
  have h_step_45141 : ContinuousAt g 0 := (hga 0 h_step_20435).continuousAt
  have h_step_40402 : DifferentiableAt ℂ g 0 := (hga 0 h_step_20435).differentiableAt
  have h_step_37919 : DifferentiableAt ℂ Y 0 := (h_step_46113 0 h_step_15414).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp h_step_45141).eventually_ne hi
  have h_step_10167 : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 h_step_37919 i).div (differentiableAt_pi.1 h_step_40402 i) hi
  have h_step_55487 : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [h_step_15173 0 h_step_1978, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have h_step_6783 : Y w = P w • g w := hw1
    have h_step_40667 : Y w i = P w * g w i := by rw [h_step_6783]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [h_step_40667, mul_div_cancel_right₀ _ hwi]
    rw [this, h_step_6783]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (h_step_25994.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h_step_10167.continuousAt.smul h_step_45141)).1 h_step_55487
  have h_step_13109 : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h_step_13109
    exact h_step_33655 h_step_13109
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, h_step_13109.symm, h_step_10167.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (h_step_2469 z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma deriv_le_of_complex_dist_lem {M : ℕ} {S : Set (AuxStruct22 M)} {D : ℝ}
    (hD : ∀ X : ℂ → AuxStruct22 M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      aux_decl_566 (X 0) (deriv X 0) ≤ D)
    {G : ℂ → AuxStruct22 M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (h_step_39906 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    aux_decl_566 (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have aux_sym_5944 : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have h_step_41509 : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ aux_sym_5944 fun w hw => h_step_39906 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, norm_eq_of_complex_lem_17] at h
  norm_num at h
  linarith

theorem aux_lem_3618 : auxDef_13354 := by
  intro hG hB N n M e C S a b h hS h_step_29516 he hb hab y hy hhy
  obtain ⟨aux_sym_6401, h_step_48966⟩ := hB M S hS h_step_29516
  set A : AuxStruct22 N → AuxStruct22 M := fun x i => MvPolynomial.eval x (a i)
  set aux_sym_1872 : AuxStruct22 M → AuxStruct22 N := fun v l => MvPolynomial.eval v (b l)
  have aux_sym_1012 : ContDiff ℂ 1 A := contDiff_pi.2 fun i => eval_of_mvpoly_lem_13 (a i)
  have h_step_14542 : ContDiff ℂ 1 aux_sym_1872 := contDiff_pi.2 fun l => eval_of_mvpoly_lem_13 (b l)
  have h_step_3438 : ContDiff ℂ 1 fun x : AuxStruct22 N => MvPolynomial.eval x h := eval_of_mvpoly_lem_13 h
  have hBA : ∀ x ∈ C.aux_sym_8060, aux_sym_1872 (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [aux_sym_1872, A] using (hab x hx).2 l
  have h_step_19939 : aux_sym_1872 0 = 0 := funext fun l => by
    have := eval_eq_lem_43 (hb l) 0 0
    simpa [aux_sym_1872, zero_pow he.ne'] using this
  have h_step_1989 : ∀ {k : ℕ}, Continuous fun v : AuxStruct22 k => aux_sym_1914 v := fun {k} => by
    unfold aux_sym_1914; fun_prop
  set K : AuxStruct22 M → ℝ := fun v => N * ‖fderiv ℂ aux_sym_1872 v‖ ^ 2 * aux_sym_1914 v / aux_sym_1914 (aux_sym_1872 v)
  have h_step_2249 : aux_sym_1872 (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ aux_sym_1872) := h_step_14542.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (h_step_1989.comp h_step_14542.continuous).continuousAt (aux_lt_lem_989 h_step_2249).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul h_step_1989.continuousAt)
  have aux_sym_398 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (aux_sym_1012.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (h_step_3438.continuous.continuousAt.eventually_ne hhy)
  have h_step_40844 : ∀ {k : ℕ} (v : AuxStruct22 k), 0 ≤ aux_sym_1914 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (h_step_40844 _)) (h_step_40844 _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * aux_sym_6401), ?_⟩
  filter_upwards [aux_sym_398] with x ⟨hxK, hxh⟩
  intro X hX h_step_54353
  have h_step_16266 : x ∈ C.aux_sym_8060 := h_step_54353 ▸ hX.2 0 (mem_ball_self one_pos)
  have h_step_53363 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (aux_sym_1012.differentiable one_ne_zero).comp_differentiableOn hX.1
  have h_step_2905 : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have h_step_33655 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : aux_sym_1872 (A x) = 0 := by rw [← h_step_54353, h0, h_step_19939]
    rw [hBA x h_step_16266] at h1
    exact smul_ne_zero hxh h_step_16266.1 h1
  obtain ⟨G, p, h_step_43943, h_step_39906, h_step_41509, hpd, hp0, aux_sym_5173⟩ := complex_deriv_eq_lem_3 hS h_step_53363 h_step_2905 h_step_33655
  have h_step_2380 : DifferentiableAt ℂ G 0 := h_step_43943.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h_step_19847 : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have h_step_5078 : G 0 = A x := by rw [h_step_41509, h_step_54353]
  have h_step_5871 : G 0 ≠ 0 := h_step_41509 ▸ h_step_33655
  have hF0 : aux_sym_1872 (G 0) = MvPolynomial.eval x h • x := by rw [h_step_5078, hBA x h_step_16266]
  have h_step_37145 : aux_sym_1872 (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh h_step_16266.1
  have h_step_55963 : DifferentiableAt ℂ (fun z => aux_sym_1872 (G z)) 0 := (h_step_14542.differentiable one_ne_zero (G 0)).comp 0 h_step_2380
  have h_step_50888 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (h_step_3438.differentiable one_ne_zero (X 0)).comp 0 h_step_19847
  have h_step_20743 : MvPolynomial.eval (X 0) h ≠ 0 := h_step_54353 ▸ hxh
  have h_step_8192 : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div h_step_50888 h_step_20743
  have aux_sym_2439 : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, h_step_20743]
  have h_step_55377 : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • aux_sym_1872 (G z) := by
    filter_upwards [aux_sym_5173, h_step_50888.continuousAt.eventually_ne h_step_20743, ball_mem_nhds (0 : ℂ) one_pos] with z hz h_step_20032 hzb
    have h1 : aux_sym_1872 (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : aux_sym_1872 (A (X z)) = p z ^ e • aux_sym_1872 (G z) := by
      rw [hz]; funext l; simp [aux_sym_1872, eval_eq_lem_43 (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ h_step_20032, one_smul]
  have aux_sym_6716 := deriv_eq_of_complex_nhds_lem hG h_step_55377 h_step_8192 aux_sym_2439 h_step_55963 h_step_37145
  have aux_sym_7381 := mvpoly_complex_le_lem_7 hG b hb h_step_2380 h_step_5871 h_step_37145
  have step3 := deriv_le_of_complex_dist_lem h_step_48966 h_step_43943 h_step_39906
  have h_step_101 : 0 ≤ aux_decl_566 (G 0) (deriv G 0) := (((hG M 0).2 (G 0) h_step_5871).2 (deriv G 0)).2.1
  calc aux_decl_566 x (deriv X 0) = aux_decl_566 (aux_sym_1872 (G 0)) (deriv (fun z => aux_sym_1872 (G z)) 0) := h_step_54353 ▸ aux_sym_6716
    _ ≤ K (G 0) * aux_decl_566 (G 0) (deriv G 0) := aux_sym_7381
    _ ≤ (K (A y) + 1) * aux_decl_566 (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (h_step_5078 ▸ hxK) h_step_101
    _ ≤ (K (A y) + 1) * (4 * aux_sym_6401) := mul_le_mul_of_nonneg_left step3 hK0

end aux_sym_5167.AuxNs5459
