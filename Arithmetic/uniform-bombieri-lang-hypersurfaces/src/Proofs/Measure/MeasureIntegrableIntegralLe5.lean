import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma aux_sym_7220 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma of_complex_norm_lem_11 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {T T' : ℝ} {f : ℂ → E}
    (h : integralComplexDerivDef_12 T f) (hT : T ≤ T') : integralComplexDerivDef_12 T' f :=
  ⟨h.1, fun z hz => (h.2.1 z hz).trans hT, h.2.2.trans hT⟩

private lemma of_complex_lem_826 (C : Pair N n) {T T' : ℝ} {X : ℂ → AuxStruct22 N} {c : ℂ → Fin n → AuxStruct22 C.R}
    {L : ℂ → Fin (n + 1) → AuxStruct22 C.P} (h : C.complexDistDef_11 T X c L) (hT : T ≤ T') : C.complexDistDef_11 T' X c L :=
  ⟨h.1, of_complex_norm_lem_11 h.2.1 hT, of_complex_norm_lem_11 h.2.2.1 hT, of_complex_norm_lem_11 h.2.2.2 hT⟩

private lemma of_complex_lem_38 (C : Cone N n) {T T' : ℝ} {X : ℂ → AuxStruct22 N} {B : ℂ → Fin n → AuxStruct22 N}
    {L : ℂ → Fin (n + 1) → AuxStruct22 N} (h : C.auxDef_5547 T X B L) (hT : T ≤ T') : C.auxDef_5547 T' X B L :=
  ⟨h.1, of_complex_norm_lem_11 h.2.1 hT, of_complex_norm_lem_11 h.2.2.1 hT, of_complex_norm_lem_11 h.2.2.2 hT⟩

private lemma deriv_eq_of_complex_dist_lem_4 {f g : ℂ → AuxStruct22 N} (h : EqOn f g (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) h)

private lemma eq_of_complex_dist_lem_2 {f g : ℂ → AuxStruct22 N} (h : EqOn f g (ball 0 1)) : aux_sym_1195 f = aux_sym_1195 g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_complex_dist_lem_4 h hz, h hz]

private lemma eq_of_complex_dist_lem_4 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) {f g : ℂ → AuxStruct22 N}
    (h : EqOn f g (ball 0 1)) : C.integralComplexDerivDef_2 δ φ f = C.integralComplexDerivDef_2 δ φ g :=
  setIntegral_congr_fun measurableSet_ball fun z hz => by
    rw [deriv_eq_of_complex_dist_lem_4 h hz, h hz]

private lemma eq_of_complex_dist_lem_3 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (ε : ℝ) {f g : ℂ → AuxStruct22 N}
    (h : EqOn f g (ball 0 1)) : C.aux_sym_5421 δ φ ε f = C.aux_sym_5421 δ φ ε g := by
  unfold aux_sym_1527.aux_sym_5421
  rw [h (mem_ball_self one_pos), deriv_eq_of_complex_dist_lem_4 h (mem_ball_self one_pos),
    eq_of_complex_dist_lem_4 C δ φ h, eq_of_complex_dist_lem_2 h]

private lemma of_complex_dist_lem_12 (C : aux_sym_1527 N n) {x : AuxStruct22 N} {f g : ℂ → AuxStruct22 N}
    (h : EqOn f g (ball 0 1)) (hf : C.AuxNs331 x f) : C.AuxNs331 x g := by
  obtain ⟨⟨hd, hp⟩, ⟨c, hc⟩, hi⟩ := hf
  refine ⟨⟨hd.congr fun z hz => (h hz).symm, fun z hz => ?_⟩, ⟨c, ?_⟩, ?_⟩
  · rw [← h hz]
    exact hp z hz
  · rw [← h (mem_ball_self one_pos)]
    exact hc
  · refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
    dsimp only
    rw [deriv_eq_of_complex_dist_lem_4 h hz, h hz]

private lemma norm_eq_of_complex_lem_17 (y V : AuxStruct22 N) (c : ℂ) : aux_decl_566 y (c • V) = ‖c‖ ^ 2 * aux_decl_566 y V := by
  have h1 : aux_sym_1914 (c • V) = ‖c‖ ^ 2 * aux_sym_1914 V := by
    simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  simp only [aux_decl_566, h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma integral_complex_le_of_integrable_lem {X : ℂ → AuxStruct22 N}
    (hi : IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball 0 1)) {r : ℝ} (hr : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) ≤ aux_sym_1195 X :=
  setIntegral_mono_set hi (Eventually.of_forall fun _ => div_nonneg (aux_sym_7220 _) (aux_sym_7220 _))
    (ae_of_all _ (ball_subset_ball hr))

private lemma le_of_complex_lem_103 (X : ℂ → AuxStruct22 N) : 0 ≤ aux_sym_1195 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (aux_sym_7220 _) (aux_sym_7220 _)

private lemma log_lt_lem_27 (a c m : ℝ) (hm : 0 < m) :
    ∃ r ∈ Ioo (0 : ℝ) 1, (1 - r ^ 2) * a + c * (-Real.log r) < m := by
  have hc : ContinuousAt (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) 1 :=
    ((continuousAt_const.sub (continuousAt_id.pow 2)).mul continuousAt_const).add
      (continuousAt_const.mul (Real.continuousAt_log one_ne_zero).neg)
  have ht : Tendsto (fun r : ℝ => (1 - r ^ 2) * a + c * (-Real.log r)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr'⟩ := (h1.and (ht.eventually (eventually_lt_nhds hm))).exists
  exact ⟨r, hr, hr'⟩

theorem aux_lem_6386 : auxDef_6958 := by
  intro _ h_step_42902 h_step_31152 h_step_32598 h_step_14043 h_step_3579 h_step_6888 N n C δ φ x D v hδ hsup hx hD hL hV
  have hinv : auxDef_262 φ := hsup.1
  obtain ⟨A, hA⟩ := h_step_6888 N n C δ φ hδ hsup
  obtain ⟨b, hb⟩ := h_step_31152 N n C δ φ hinv
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη₁ : 0 < η / 3 := by positivity
  obtain ⟨ε, hε, X, h_step_20073, h_step_52623, hchar⟩ :=
    h_step_14043 N n C δ φ x D hinv hx hD hL (η / 3 / (|A| + 1)) (by positivity)
  obtain ⟨Y, h_step_22558, hYX, h_step_48024⟩ := h_step_3579 N n C δ φ x ε X hinv hε h_step_20073
  have hXY : EqOn X Y (ball 0 1) := hYX.symm
  have h_step_23228 : C.AuxNs331 x Y := of_complex_dist_lem_12 C hXY h_step_20073.1
  have h_step_38122 : aux_sym_1195 Y = aux_sym_1195 X := (eq_of_complex_dist_lem_2 hXY).symm
  have h_step_29497 : C.integralComplexDerivDef_2 δ φ Y = C.integralComplexDerivDef_2 δ φ X := (eq_of_complex_dist_lem_4 C δ φ hXY).symm
  have h_step_52789 : C.aux_sym_5421 δ φ ε Y = C.aux_sym_5421 δ φ ε X := (eq_of_complex_dist_lem_3 C δ φ ε hXY).symm
  obtain ⟨T₁, hT₁⟩ := h_step_32598 N n C.toPair Y h_step_22558 h_step_48024
  obtain ⟨T₂, hT₂⟩ := h_step_42902 N n C.toPair.toCone Y h_step_22558 h_step_48024
  obtain ⟨θ, hθ, h_step_23956⟩ := hA (max T₁ T₂) ε hε (η / 3) hη₁
  obtain ⟨r, hr, h_step_41736⟩ :=
    log_lt_lem_27 |aux_decl_566 (Y 0) (deriv Y 0)| (|b| * aux_sym_1195 Y) (min θ (η / 3)) (lt_min hθ hη₁)
  obtain ⟨c, L, aux_sym_10160⟩ := hT₁ r hr
  obtain ⟨B, M, h_step_18645⟩ := hT₂ r hr
  have h_step_6664 := of_complex_lem_826 C.toPair aux_sym_10160 (le_max_left T₁ T₂)
  have h_step_27182 := of_complex_lem_38 C.toPair.toCone h_step_18645 (le_max_right T₁ T₂)
  obtain ⟨hadm, h_step_39328, h_step_51807⟩ := hb x Y h_step_23228 r hr
  have h_step_4308 : 0 ≤ aux_sym_1195 Y := le_of_complex_lem_103 Y
  have h_step_52888 : aux_sym_1195 (fun z => Y (r * z)) ≤ aux_sym_1195 Y := by
    rw [h_step_39328]
    exact integral_complex_le_of_integrable_lem h_step_23228.2.2 hr.2.le
  have h_step_4086 : 0 ≤ aux_sym_1195 (fun z => Y (r * z)) := le_of_complex_lem_103 _
  have aux_sym_5417 : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hcd : |C.integralComplexDerivDef_2 δ φ Y - C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z))| ≤
      |b| * aux_sym_1195 Y * (-Real.log r) :=
    h_step_51807.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self b) h_step_4308) aux_sym_5417)
  have aux_sym_2511 : deriv (fun z => Y (r * z)) 0 = (r : ℂ) • deriv Y 0 := by
    rw [deriv_comp_mul_left, mul_zero]
  have aux_sym_4352 : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgr : C.aux_sym_5421 δ φ ε (fun z => Y (r * z)) = r ^ 2 * aux_decl_566 (Y 0) (deriv Y 0) -
      C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z)) - ε * aux_sym_1195 (fun z => Y (r * z)) := by
    simp only [aux_sym_1527.aux_sym_5421, aux_sym_2511, norm_eq_of_complex_lem_17, aux_sym_4352, mul_zero]
  have h_step_5591 : C.aux_sym_5421 δ φ ε Y = aux_decl_566 (Y 0) (deriv Y 0) - C.integralComplexDerivDef_2 δ φ Y - ε * aux_sym_1195 Y := rfl
  have hf1 := mul_le_mul_of_nonneg_left (le_abs_self (aux_decl_566 (Y 0) (deriv Y 0))) h1r
  have hf2 := mul_nonneg h1r (abs_nonneg (aux_decl_566 (Y 0) (deriv Y 0)))
  have hc1 := neg_abs_le (C.integralComplexDerivDef_2 δ φ Y - C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z)))
  have aux_sym_514 := le_abs_self (C.integralComplexDerivDef_2 δ φ Y - C.integralComplexDerivDef_2 δ φ (fun z => Y (r * z)))
  have he1 := mul_le_mul_of_nonneg_left h_step_52888 hε.le
  have hm1 := min_le_left θ (η / 3)
  have aux_sym_3668 := min_le_right θ (η / 3)
  have h_step_36039 := mul_nonneg (mul_nonneg (abs_nonneg b) h_step_4308) aux_sym_5417
  have h_step_42453 : ∀ Z, C.AuxNs331 x Z → C.aux_sym_5421 δ φ ε Z ≤ C.aux_sym_5421 δ φ ε (fun z => Y (r * z)) + θ := by
    intro Z aux_sym_5944
    have := h_step_20073.2 Z aux_sym_5944
    linarith
  have aux_sym_4750 := h_step_23956 x (fun z => Y (r * z)) c L B M v h_step_6664 h_step_27182 hadm hV h_step_42453
  have hw : ε * (1 + aux_sym_1195 (fun z => Y (r * z))) ≤ η / 3 / (|A| + 1) := by
    rw [h_step_38122] at h_step_52888
    nlinarith
  have hA1 : A * (ε * (1 + aux_sym_1195 (fun z => Y (r * z)))) ≤ |A| * (ε * (1 + aux_sym_1195 (fun z => Y (r * z)))) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (mul_nonneg hε.le (by linarith))
  have hA2 := mul_le_mul_of_nonneg_left hw (abs_nonneg A)
  have aux_sym_5044 : |A| * (η / 3 / (|A| + 1)) ≤ η / 3 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  have hAε : A * ε * (1 + aux_sym_1195 (fun z => Y (r * z))) = A * (ε * (1 + aux_sym_1195 (fun z => Y (r * z)))) := by ring
  linarith

end aux_sym_5167.AuxNs5459.AuxNs376
