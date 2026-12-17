import Proofs.General.AuxLemmas772
import Proofs.Topology.ComplexEventuallyNhds6
import Proofs.Measure.MeasureIntegrableIntegral49

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.aux_sym_7962.Order

private theorem integral_dist_eq_of_integrable_lem {f : ℂ → ℝ} (S : Finset ℂ) (r : ℂ → ℝ) {R : ℝ}
    (hf : IntegrableOn f (ball 0 R)) (hsub : ∀ b ∈ S, ball b (r b) ⊆ ball 0 R)
    (hdisj : ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → Disjoint (ball b (r b)) (ball b' (r b'))) :
    ∫ t in ball 0 R, f t = (∫ t in ball 0 R \ ⋃ b ∈ S, ball b (r b), f t) + ∑ b ∈ S, ∫ t in ball b (r b), f t := by
  have hU : (⋃ b ∈ S, ball b (r b)) ⊆ ball 0 R := iUnion₂_subset hsub
  have h_step_14736 : MeasurableSet (⋃ b ∈ S, ball b (r b)) := Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball
  conv_lhs => rw [← sdiff_union_of_subset hU]
  rw [setIntegral_union disjoint_sdiff_left h_step_14736 (hf.mono_set sdiff_subset) (hf.mono_set hU),
    integral_biUnion_finset S (fun _ _ => measurableSet_ball)
      (fun b hb b' hb' aux_sym_8036 => hdisj b hb b' hb' (Ne.symm aux_sym_8036)) (fun b hb => hf.mono_set (hsub b hb))]

private theorem integral_deriv_of_complex_lem_2 (a : ℂ → ℂ →L[ℝ] ℝ) (r : ℝ) :
    aux_decl_543 (fun t => a t) none r =
      -∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ) := by
  have h_step_7790 : aux_decl_240 none r = fun θ => circleMap 0 r⁻¹ (-θ) := by
    funext θ
    simp only [aux_decl_240, Option.elim, circleMap, zero_add, ofReal_inv, ofReal_neg, neg_mul, Complex.exp_neg, mul_inv]
  have hper : Function.Periodic (fun θ => a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ)) (2 * Real.pi) := by
    intro θ
    simp only [deriv_circleMap, periodic_circleMap 0 r⁻¹ θ]
  unfold aux_decl_543
  rw [h_step_7790]
  simp only [deriv_comp_neg, map_neg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun θ => a (circleMap 0 r⁻¹ θ) (deriv (circleMap 0 r⁻¹) θ))]
  congr 1
  have h := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simp only [neg_add_cancel, zero_add, neg_zero] at h ⊢
  exact h

theorem aux_lem_1228 : auxDef_7269 := by
  intro aux_sym_8186 S a r ha hr hS
  set R := (r none)⁻¹ with hR
  have h_step_12408 : 0 < R := inv_pos.2 (hr none)
  obtain ⟨a', ha', heq⟩ := ComplexEventuallyNs2.complex_nhds_le_of_finset_lem S a (fun b => r (some b)) ha (fun b _ => hr b)
    (fun b hb b' hb' aux_sym_8036 => (hS b hb).2 b' hb' aux_sym_8036)
  set D := ball (0 : ℂ) R \ ⋃ b ∈ S, ball b (r b)
  have hout : ∀ t ∈ D, ∀ b ∈ S, r b ≤ ‖t - b‖ := by
    intro t ht b hb
    have := ht.2
    simp only [mem_iUnion, not_exists, mem_ball, dist_eq_norm] at this
    exact not_lt.1 (this b hb)
  have h_step_40068 : ∀ t ∈ D, complexDerivDef_37 a' t = complexDerivDef_37 a t := by
    intro t ht
    simp only [complexDerivDef_37, (heq t (hout t ht)).fderiv_eq]
  have hcont : Continuous (complexDerivDef_37 a') := by
    have h := ha'.continuous_fderiv one_ne_zero
    unfold complexDerivDef_37
    fun_prop
  have hint' : IntegrableOn (complexDerivDef_37 a') (ball 0 R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have h_step_48837 : MeasurableSet D := measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have h_step_34189 : IntegrableOn (complexDerivDef_37 a) D :=
    (hint'.mono_set sdiff_subset).congr_fun (fun t ht => h_step_40068 t ht) h_step_48837
  refine ⟨h_step_34189, ?_⟩
  have hsub : ∀ b ∈ S, ball b (r b) ⊆ ball 0 R := by
    intro b hb t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [sub_zero]
    calc ‖t‖ = ‖(t - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - b‖ + ‖b‖ := norm_add_le _ _
      _ < r b + ‖b‖ := by linarith
      _ < R := by linarith [(hS b hb).1]
  have hdisj : ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → Disjoint (ball b (r b)) (ball b' (r b')) := by
    intro b hb b' hb' aux_sym_8036
    refine ball_disjoint_ball ?_
    rw [dist_comm, dist_eq_norm]
    exact ((hS b hb).2 b' hb' aux_sym_8036).le
  have hsplit := integral_dist_eq_of_integrable_lem (f := complexDerivDef_37 a') S (fun b => r b) hint' hsub hdisj
  rw [MeasureIntegrableNs15.integral_deriv_eq_of_complex_lem_2 aux_sym_8186.aux_sym_6007.green ha' 0 h_step_12408] at hsplit
  have hball : ∀ b ∈ S, ∫ t in ball b (r b), complexDerivDef_37 a' t =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap b (r b) θ) (deriv (circleMap b (r b)) θ) := by
    intro b hb
    rw [MeasureIntegrableNs15.integral_deriv_eq_of_complex_lem_2 aux_sym_8186.aux_sym_6007.green ha' b (hr b)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := (heq (circleMap b (r b) θ) ?_).eq_of_nhds
    · rw [h]
    intro b' hb'
    have hn : ‖circleMap b (r b) θ - b‖ = r b := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (hr b)]
    by_cases h_step_51704 : b' = b
    · subst h_step_51704; exact hn.ge
    · have h1 := (hS b hb).2 b' hb' h_step_51704
      have h2 : ‖b' - b‖ ≤ ‖circleMap b (r b) θ - b'‖ + ‖circleMap b (r b) θ - b‖ := by
        calc ‖b' - b‖ = ‖(circleMap b (r b) θ - b) - (circleMap b (r b) θ - b')‖ := by congr 1; ring
          _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
  have h_step_16529 : ∫ θ in (0 : ℝ)..2 * Real.pi, a' (circleMap 0 R θ) (deriv (circleMap 0 R) θ) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap 0 R θ) (deriv (circleMap 0 R) θ) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := (heq (circleMap 0 R θ) ?_).eq_of_nhds
    · rw [h]
    intro b hb
    have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos h_step_12408]
    have h2 : ‖circleMap 0 R θ‖ ≤ ‖circleMap 0 R θ - b‖ + ‖b‖ := by
      calc ‖circleMap 0 R θ‖ = ‖(circleMap 0 R θ - b) + b‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith [(hS b hb).1]
  rw [Finset.sum_congr rfl hball, h_step_16529] at hsplit
  rw [Finset.sum_insertNone, integral_deriv_of_complex_lem_2, neg_add, neg_neg, ← hR]
  rw [setIntegral_congr_fun h_step_48837 (fun t ht => (h_step_40068 t ht).symm)]
  have hsome : ∀ b ∈ S, aux_decl_543 (fun t => a t) (some b) (r (some b)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, a (circleMap b (r b) θ) (deriv (circleMap b (r b)) θ) := fun b _ => rfl
  rw [Finset.sum_congr rfl hsome]
  change _ = (∫ t in D, complexDerivDef_37 a' t) + _ at hsplit
  linarith

end aux_sym_5167.aux_sym_7962.Order
