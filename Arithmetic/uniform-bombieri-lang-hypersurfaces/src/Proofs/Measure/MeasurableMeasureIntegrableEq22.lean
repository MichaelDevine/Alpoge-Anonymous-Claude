import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547)

theorem exp_log_eq_lem_12 (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem aux_le_lem_1037 {m : ℕ} (z : AuxStruct22 m) : 0 ≤ aux_sym_1914 z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem aux_lem_4655 : auxDef_13395 := by
  intro aux_sym_6199 aux_sym_8456 aux_sym_8632 aux_sym_5549 aux_sym_10994
  obtain ⟨c0, h_step_32568⟩ := aux_sym_5549
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 aux_sym_3785 hg h_step_42243
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.aux_decl_610 := aux_sym_6199.germ (n + 1) Y C hC
  have hM : C.MeasurableMeasureIntegralStruct := aux_sym_6199.mass (n + 1) Y C hC
  have hF : C.AuxNs5246 := aux_sym_6199.form (n + 1) Y C hC
  have aux_sym_8119 := aux_sym_8456 n a
  have h_step_40184 : ∀ z, AnalyticAt ℂ (aux_sym_3447 a) z := fun z => (aux_sym_8119.1 z).1
  have hlc : Continuous (aux_sym_3447 a) := continuous_iff_continuousAt.2 fun z => (h_step_40184 z).continuousAt
  have h_step_51377 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have h_step_37854 : 0 ≤ aux_sym_1914 a := aux_le_lem_1037 a
  set S : Set (AuxStruct22 (n + 1)) := C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_step_43592 : S ⊆ C.base := inter_subset_left
  have h_step_50624 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.aux_decl_105 S).aux_sym_8606 := hG.restrict S hSo h_step_43592
  have h_step_39906 : (C.aux_decl_105 S).aux_decl_610 := aux_sym_6199.germ (n + 1) Y _ hCS
  have aux_sym_3059 : (C.aux_decl_105 S).MeasurableMeasureIntegralStruct := aux_sym_6199.mass (n + 1) Y _ hCS
  obtain ⟨G, v, h_step_17112, h_step_2799, h_step_22868⟩ := h_step_32568 n Y C a g ε hC hε0 hg
  set κ : AuxStruct22 (n + 1) → ℝ := fun z => Real.log (1 + aux_sym_1914 z) with hκ
  set f : AuxStruct22 (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖aux_sym_3447 a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + aux_sym_1914 a)) with hK0
  set s : AuxStruct22 (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have h_step_53948 : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ aux_sym_3547 κ z w := fun z =>
    (aux_sym_8632 (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, aux_sym_3547 f z w =
        ε ^ 2 * ‖fderiv ℂ (aux_sym_3447 a) z w‖ ^ 2 / (ε ^ 2 + ‖aux_sym_3447 a z‖ ^ 2) ^ 2 :=
    fun z => (aux_sym_8632 (n + 1) z (ε ^ 2) hε2).2 (aux_sym_3447 a) (h_step_40184 z)
  have hfl : ∀ z w, 0 ≤ aux_sym_3547 f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have aux_sym_4289 : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (h_step_53948 z).1).sub contDiffAt_const
  have h_step_2902 : ∀ z w, aux_sym_3547 s z w = aux_sym_3547 f z w - aux_sym_3547 κ z w := by
    intro z w
    have h2 : ∀ {q : AuxStruct22 (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := aux_sym_6199.second.fld_240 (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (h_step_53948 z).1)) contDiffAt_const
    have e2 := aux_sym_6199.second.fld_240 (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (h_step_53948 z).1)
    calc aux_sym_3547 s z w = aux_sym_3547 (fun z => f z - κ z) z w - aux_sym_3547 (fun _ => K0) z w := e1.2.1
      _ = aux_sym_3547 f z w - aux_sym_3547 κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := aux_le_lem_1037 z
    have hl := (aux_sym_8119.1 z).2.1
    have h_step_26785 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le aux_sym_3785
    have key : ε ^ 2 + ‖aux_sym_3447 a z‖ ^ 2 ≤ (1 + aux_sym_1914 z) * (2 * (1 + aux_sym_1914 a)) := by
      nlinarith [mul_nonneg h_step_37854 hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have h_step_8618 : ContDiffOn ℝ ∞ κ C.base := fun z _ => (h_step_53948 z).1.contDiffWithinAt
  have h_step_21305 := hF.aux_sym_5807 φ κ hφ.1 h_step_8618
  have h_step_51029 : C.aux_decl_1008 φ' :=
    ⟨h_step_21305.1, fun x hx w => by
      rw [h_step_21305.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((h_step_53948 _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with h_step_29193
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have h_step_46593 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have aux_sym_8786 : ContinuousOn g (C.p ⁻¹' S) := (h_step_39906.smooth ℂ g (h_step_39906.aux_sym_5811 g hg).1).1
  have hφc : ContinuousOn φ' C.aux_sym_94 := (hG.smooth ℝ φ' h_step_51029.1).1
  have h_step_9110 : C.p ⁻¹' S ⊆ C.aux_sym_94 := preimage_mono h_step_43592
  have h_step_15177 : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (aux_sym_8786.norm.pow 2)).mul (hφc.mono h_step_9110).neg.rexp
  have h_step_47644 : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (aux_sym_3059.cont ℝ h h_step_15177).1
  have aux_sym_8602 : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg h_step_51377 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have aux_sym_8385 : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg h_step_51377 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg h_step_51377 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨h_step_47644, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall aux_sym_8602)]
    exact lt_of_le_of_lt aux_sym_8385 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [h_step_46593, integrable_indicator_iff h_step_50624]; exact hhi
  have aux_sym_2202 : ∀ x ∈ C.aux_sym_94, 0 ≤ F x ∧ ∀ w, 0 ≤ C.aux_sym_5807 φ' x w + aux_sym_3547 s (C.p x) w ∧
      ‖aux_sym_352 (v x) w‖ ^ 2 ≤ F x * (C.aux_sym_5807 φ' x w + aux_sym_3547 s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.aux_sym_5807 φ' x w + aux_sym_3547 s (C.p x) w = C.aux_sym_5807 φ x w + aux_sym_3547 f (C.p x) w := by
      intro w; rw [h_step_21305.2 x hx w, h_step_2902]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg h_step_51377 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.aux_sym_5807 φ x w + aux_sym_3547 f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, h_step_54295, hb⟩ := h_step_22868 x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have h_step_36299 : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [h_step_36299]
      calc ‖aux_sym_352 (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * aux_sym_3547 f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * aux_sym_3547 f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.aux_sym_5807 φ x w + aux_sym_3547 f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg h_step_51377 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have h_step_54248 : ε ≤ ‖aux_sym_3447 a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : aux_sym_352 (0 : AuxStruct22 (n + 1)) w = 0 := by simp [aux_sym_352]
      rw [(h_step_54295 h_step_54248).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, aux_sym_1520⟩ := aux_sym_10994 (n + 1) Y C φ' F s v hC hpc h_step_51029
    (fun z _ => (aux_sym_4289 z).contDiffWithinAt) (fun z _ => hs0 z) h_step_17112 hint aux_sym_2202
  have h_step_21675 : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), h_step_46593, integral_indicator h_step_50624,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall aux_sym_8602), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - aux_sym_3447 a (C.p x) * u x, h_step_2799 u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := h_step_22868 x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have aux_sym_9897 : Continuous s := continuous_iff_continuousAt.2 fun z => (aux_sym_4289 z).continuousAt
  have huc : ContinuousOn u C.aux_sym_94 := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with h_step_269
  have h_step_54273 : ContinuousOn h2 C.aux_sym_94 :=
    (huc.norm.pow 2).mul (hφc.sub (aux_sym_9897.comp hC.cont).continuousOn).neg.rexp
  have h_step_43096 : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 h_step_54273).1.aemeasurable
  have aux_sym_9466 : 0 ≤ 4 * (1 + aux_sym_1914 a) := by linarith
  have h_step_42908 : ∀ᵐ x ∂C.μ, wt (fun x => G x - aux_sym_3447 a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + aux_sym_1914 a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.fld_2129] with x hx
    obtain ⟨h_step_2695, -, h_step_54295, -⟩ := h_step_22868 x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [aux_le_lem_1037 (C.p x)])
    have h_step_40989 : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2 := by positivity
    have aux_sym_8526 : e * (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2) =
        2 * (1 + aux_sym_1914 a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, h_step_40989]
      exact exp_log_eq_lem_12 _ _ _ _ hL (by linarith)
    have hr : ‖G x - aux_sym_3447 a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + aux_sym_1914 a) * h2 x := by
      have e1 : ‖G x - aux_sym_3447 a (C.p x) * u x‖ ≤ ‖G x‖ + ‖aux_sym_3447 a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - aux_sym_3447 a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖aux_sym_3447 a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - aux_sym_3447 a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (aux_sym_3447 a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖aux_sym_3447 a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - aux_sym_3447 a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖aux_sym_3447 a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖aux_sym_3447 a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + aux_sym_1914 a) * h2 x := by rw [aux_sym_8526, h_step_269]; ring
    have h_step_23409 : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h_step_2695 2) _ he0.le (sq_nonneg _)
        rw [he, h_step_40989, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have h_step_54248 : ε ≤ ‖aux_sym_3447 a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (h_step_54295 h_step_54248).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - aux_sym_3447 a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - aux_sym_3447 a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + aux_sym_1914 a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + aux_sym_1914 a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg aux_sym_9466 (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul aux_sym_9466, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le aux_sym_3785)
  calc ∫⁻ x, wt (fun x => G x - aux_sym_3447 a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + aux_sym_1914 a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae h_step_42908
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + aux_sym_1914 a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (h_step_43096.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator h_step_50624]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + aux_sym_1914 a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact h_step_42243.trans (by gcongr)
        · exact aux_sym_1520.trans h_step_21675
    _ = ENNReal.ofReal (2 + 4 * (1 + aux_sym_1914 a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul aux_sym_9466,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg aux_sym_9466 (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + aux_sym_1914 a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end aux_sym_5167.aux_sym_7962.AuxNs289
