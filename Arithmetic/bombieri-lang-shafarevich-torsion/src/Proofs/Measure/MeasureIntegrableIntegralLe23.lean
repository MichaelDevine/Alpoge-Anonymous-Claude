import Proofs.General.AuxLemmas649
import Proofs.Calculus.ComplexDerivTendstoLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma norm_le_lem_319 (v : AuxStruct22 N) : ‖v‖ ^ 2 ≤ aux_sym_1914 v := by
  have h0 : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have aux_sym_6589 : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) aux_sym_6589 2
    _ = aux_sym_1914 v := Real.sq_sqrt h0

private lemma norm_le_lem_320 (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  calc aux_sym_1914 v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma aux_sym_6697 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma eq_of_complex_lem_241 (y V : AuxStruct22 N) (c : ℂ) : aux_decl_566 y (c • V) = ‖c‖ ^ 2 * aux_decl_566 y V := by
  simp only [aux_decl_566, aux_eq_lem_2454, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma integral_complex_le_lem_13 (hD : integralComplexDerivDef) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} {x : AuxStruct22 N} {ε : ℝ} {X : ℂ → AuxStruct22 N} (hφ : auxDef_262 φ) (hε : 0 < ε)
    (hX : C.complexDef_7 δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      aux_sym_1195 X - ∫ z in ball (0 : ℂ) r, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := aux_decl_566 (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * aux_sym_1195 X|) / ε, by positivity, fun r hr1 aux_sym_4352 => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, aux_sym_9403, hch⟩ := hb x X hX.1 r ⟨hr0, aux_sym_4352⟩
  have hg := hX.2 _ hadm
  have h_step_17414 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have aux_sym_2511 : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h_step_54353 : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using h_step_17414.hasDerivAt
    exact (h_step_54353.scomp (0 : ℂ) hh).deriv
  simp only [aux_sym_1527.aux_sym_5421, mul_zero, aux_sym_2511, eq_of_complex_lem_241, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    aux_sym_9403] at hg
  rw [← hf] at hg
  have h_step_46413 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le aux_sym_4352.le)
  have aux_sym_5417 : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.integralComplexDerivDef_2 δ φ (fun z => X (r * z)) - C.integralComplexDerivDef_2 δ φ X ≤ b * aux_sym_1195 X * (-Real.log r) := by
    have := neg_abs_le (C.integralComplexDerivDef_2 δ φ X - C.integralComplexDerivDef_2 δ φ fun z => X (r * z))
    linarith
  have h4 : b * aux_sym_1195 X * (-Real.log r) ≤ |b * aux_sym_1195 X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) aux_sym_5417 h_step_46413 (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma complex_deriv_le_lem (hE : integrableIntegralComplexDef) (hD : integralComplexDerivDef) {C : aux_sym_1527 N n} {δ : ℝ}
    {φ : AuxStruct22 N → ℝ} {x : AuxStruct22 N} {ε : ℝ} {X : ℂ → AuxStruct22 N} (hφ : auxDef_262 φ) (hε : 0 < ε)
    (hX : C.complexDef_7 δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := integral_complex_le_lem_13 hD hφ hε hX
  set e : ℂ → ℝ := fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) with he
  have h_step_41183 : aux_sym_1195 X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have aux_sym_8036 : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (aux_sym_6697 _) (aux_sym_6697 _)
  obtain ⟨b', hb'⟩ := hE N (aux_sym_1195 X)
  have h_step_35436 : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a aux_sym_4153 aux_sym_2090
    set s := (1 - ‖a‖) / 2 with h_step_18713
    set r := (3 * ‖a‖ - 1) / 2 with h_step_7004
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have h_step_45345 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ aux_sym_1195 X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set h_step_45345)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub h_step_45345).eventuallyLE
      rw [h_step_41183]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ aux_sym_1195 X := by
      rw [h_step_41183]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have h_step_21099 := hb' X a s hs (hd.mono hsub) (fun z hz => aux_sym_8036 z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have aux_sym_10106 : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have h_step_21241 : 1 - r = 3 * s := by linarith
      rw [h_step_21241] at aux_sym_10106
      linarith
    have h_step_256 := le_of_mul_le_mul_left h7 hs
    have h_step_42554 : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [h_step_18713]; ring
    linarith
  have h_step_20265 : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have h_step_34046 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := h_step_20265.exists_bound_of_continuousOn (hdc.mono h_step_34046)
  obtain ⟨z0, h_step_18726, aux_sym_2099⟩ := h_step_20265.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono h_step_34046))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (aux_sym_8036 z0 (h_step_34046 h_step_18726))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases aux_sym_4153 : 2 / 3 ≤ ‖a‖
  · have h1 := h_step_35436 a aux_sym_4153 ha'
    have hpos : 0 < aux_sym_1914 (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (aux_sym_8036 a ha); positivity) (norm_le_lem_319 _)
    have hq : aux_sym_1914 (deriv X a) = e a * aux_sym_1914 (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ aux_sym_1914 (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (norm_le_lem_319 _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * aux_sym_1914 (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (norm_le_lem_320 _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have aux_sym_10452 : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have h_step_47264 := hD a aux_sym_10452
    have aux_sym_10627 : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 aux_sym_2099 a aux_sym_10452
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_step_47264 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le aux_sym_10627 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem aux_lem_4521 : auxDef_4578 := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := complex_deriv_le_lem hE hD hφ hε hX
  have hS : IsClosed {y : AuxStruct22 N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, h_step_43800, hYX, h_step_2905, B, hB⟩ := aux_sym_5167.AuxNs5459.ComplexDerivNs11.complex_continuous_ne_zero_of_deriv_lem hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have h_step_53363 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨h_step_43800, h_step_53363, ?_⟩, hYX, fun z hz => ⟨(h_step_2905 z hz).2, (h_step_2905 z hz).1⟩⟩
  have aux_sym_2511 : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((h_step_53363.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have h_step_48588 : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < aux_sym_1914 (X z) := lt_of_lt_of_le (by positivity) (norm_le_lem_319 (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [aux_sym_2511 hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ aux_sym_1914 (deriv X z) := norm_le_lem_319 _
    _ = aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) * aux_sym_1914 (X z) := by field_simp
    _ ≤ aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_le_lem_320 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (aux_sym_6697 _) hpos.le)
    _ = N * B ^ 2 * (aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) := mul_comm _ _

end aux_sym_5167.AuxNs5459.AuxNs376
