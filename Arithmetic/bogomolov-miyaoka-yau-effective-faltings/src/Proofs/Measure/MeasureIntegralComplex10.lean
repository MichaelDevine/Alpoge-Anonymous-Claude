import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegral6
import Proofs.Measure.MeasurableMeasureIntegrableLe23
import Proofs.Measure.MeasurableMeasureIntegrableEq6

noncomputable section

namespace aux_sym_5167.AuxNs5459

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev auxDef_6137 (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def aux_sym_9169 (n k : ℕ) : ContDiffBump (0 : AuxStruct22 n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def measureComplexDef_2 {n : ℕ} (k : ℕ) (f : AuxStruct22 n → ℂ) : AuxStruct22 n → ℂ :=
  (aux_sym_9169 n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma aux_le_lem_7397 {n : ℕ} (k : ℕ) : (aux_sym_9169 n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma measure_eq_zero_of_norm_lem {n : ℕ} (k : ℕ) (t : AuxStruct22 n) (ht : 1 ≤ ‖t‖) :
    (aux_sym_9169 n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((aux_sym_9169 n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (aux_le_lem_7397 k).trans ht
  simpa using h

private lemma eq_zero_of_complex_norm_lem_8 {n : ℕ} {f : AuxStruct22 n → ℂ} {R : ℝ} (hf : ∀ x : AuxStruct22 n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : AuxStruct22 n) (hy : R + 1 < ‖y‖) : measureComplexDef_2 k f y = 0 :=
  MeasureIntegrableNs40.measure_eq_zero_of_norm_lem_2 (measure_eq_zero_of_norm_lem k) hf y hy

private lemma of_measure_complex_lem {n : ℕ} {f : AuxStruct22 n → ℂ} {R : ℝ} (hf : ∀ x : AuxStruct22 n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : auxDef_8083 univ (measureComplexDef_2 k f) := by
  refine ⟨MeasureIntegrableNs40.measure_lem_3 ((aux_sym_9169 n k).contDiff_normed (μ := volume))
    ((aux_sym_9169 n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact eq_zero_of_complex_norm_lem_8 hf k y (by simpa using hy)

private lemma measure_tendsto_of_complex_lem_2 {n : ℕ} {f : AuxStruct22 n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => measureComplexDef_2 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine MeasurableMeasureNs31.measure_tendsto_of_complex_lem (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma sum_eq_of_measure_integral_lem {n : ℕ} {α : Fin n → AuxStruct22 n → ℂ} {β : AuxStruct22 n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, auxDef_8083 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * aux_sym_310 θ y (aux_decl_1015 j))
    (k : ℕ) (y : AuxStruct22 n) : ∑ j, aux_sym_310 (measureComplexDef_2 k (α j)) y (aux_decl_1015 j) = measureComplexDef_2 k β y := by
  have hθ := MeasureIntegrableNs40.complex_lem_337 ((aux_sym_9169 n k).contDiff_normed (μ := volume))
    ((aux_sym_9169 n k).hasCompactSupport_normed (μ := volume)) y
  simp only [measureComplexDef_2, MeasureIntegrableNs40.measure_integral_eq_lem_3 ((aux_sym_9169 n k).contDiff_normed (μ := volume))
    ((aux_sym_9169 n k).hasCompactSupport_normed (μ := volume)) (hα _), MeasureIntegrableNs40.measure_integral_eq_lem_2,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => MeasureIntegrableNs40.integrable_of_measure_complex_lem (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma eq_of_measure_integral_lem_2 {n : ℕ} {α : Fin n → AuxStruct22 n → ℂ} {g : AuxStruct22 n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, auxDef_8083 univ θ → ∫ y, g y * θ y = -∫ y, (α l y * aux_sym_1609 θ y (aux_decl_1015 j) - α j y * aux_sym_1609 θ y (aux_decl_1015 l)))
    (k : ℕ) (y : AuxStruct22 n) :
    aux_sym_1609 (measureComplexDef_2 k (α l)) y (aux_decl_1015 j) - aux_sym_1609 (measureComplexDef_2 k (α j)) y (aux_decl_1015 l) = measureComplexDef_2 k g y := by
  have hθ := MeasureIntegrableNs40.complex_lem_337 ((aux_sym_9169 n k).contDiff_normed (μ := volume))
    ((aux_sym_9169 n k).hasCompactSupport_normed (μ := volume)) y
  simp only [measureComplexDef_2, MeasureIntegrableNs40.measure_integral_eq_lem_5 ((aux_sym_9169 n k).contDiff_normed (μ := volume))
    ((aux_sym_9169 n k).hasCompactSupport_normed (μ := volume)) (hα _), MeasureIntegrableNs40.measure_integral_eq_lem_2,
    hw _ hθ]
  rw [integral_sub (MeasureIntegrableNs40.integrable_of_complex_lem (hα l) hθ _)
    (MeasureIntegrableNs40.integrable_of_complex_lem (hα j) hθ _)]
  ring

private lemma norm_le_lem_308 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_le_of_complex_lem_169 (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def complexExpDef_15 {n : ℕ} (φ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (w : auxDef_6137 n → ℂ) : ℝ :=
  aux_sym_3547 φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def complexNormExpDef_9 {n : ℕ} (φ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (w : auxDef_6137 n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def aux_decl_433 {n : ℕ} (α : Fin n → AuxStruct22 n → ℂ) (β : AuxStruct22 n → ℂ) (γ : Fin n → Fin n → AuxStruct22 n → ℂ)
    (y : AuxStruct22 n) : auxDef_6137 n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma deriv_norm_le_lem_6 {n : ℕ} (f : AuxStruct22 n → ℝ) (y a b : AuxStruct22 n) :
    |aux_sym_3547 f y a - aux_sym_3547 f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : AuxStruct22 n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := norm_le_lem_308 B a b
  have h2 := norm_le_lem_308 B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : aux_sym_3547 f y a - aux_sym_3547 f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [aux_sym_3547, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_le_of_complex_lem_48 {n : ℕ} (w : auxDef_6137 n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma norm_sum_le_of_complex_lem_25 {n : ℕ} (d : Fin n → ℂ) (w : auxDef_6137 n → ℂ) :
    ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖ ≤ (1 + ∑ j, ‖d j‖) * ‖w‖ := by
  calc ‖w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)‖
      ≤ ‖w (Sum.inr (Sum.inl ()))‖ + ∑ j, ‖d j‖ * ‖w (Sum.inl j)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
        simp only [norm_mul, le_refl]
    _ ≤ ‖w‖ + ∑ j, ‖d j‖ * ‖w‖ := by
        gcongr with j
        · exact norm_le_pi_norm w _
        · exact norm_le_pi_norm w _
    _ = (1 + ∑ j, ‖d j‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

private lemma complex_norm_le_lem_93 {n : ℕ} (φ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) (a b : auxDef_6137 n → ℂ) :
    |complexNormExpDef_9 φ y a - complexNormExpDef_9 φ y b| ≤ ((1 + ∑ j, ‖aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j)
  set S := ∑ j, ‖d j‖
  set L : (auxDef_6137 n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (norm_le_of_complex_lem_169 _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact norm_sum_le_of_complex_lem_25 d _
          · exact norm_sum_le_of_complex_lem_25 d _
          · exact norm_sum_le_of_complex_lem_25 d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (norm_le_of_complex_lem_169 _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : complexNormExpDef_9 φ y a - complexNormExpDef_9 φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [complexNormExpDef_9, L, d, Finset.sum_sub_distrib]; ring
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hp : 0 ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by positivity
  calc |‖L a‖ ^ 2 - ‖L b‖ ^ 2 + (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 -
        ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2| * Real.exp (-φ y)
      ≤ ((1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) + (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) / 2) *
          Real.exp (-φ y) := by
        gcongr
        refine (abs_add_le _ _).trans (add_le_add hX ?_)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
    _ = ((1 + S) ^ 2 + (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma aux_eq_zero_lem_1141 {n : ℕ} (φ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : complexExpDef_15 φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : auxDef_6137 n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [complexExpDef_15, h, aux_sym_3547, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma aux_eq_zero_lem_575 {n : ℕ} (φ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : complexNormExpDef_9 φ y 0 = 0 := by
  simp [complexNormExpDef_9]

theorem aux_lem_757 : auxDef_7310 := by
  intro _ h_step_32330 n φ α β γ R hφ hα hβ hγ hsupp h_step_27722
  have h_step_13320 : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have h_step_3434 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have h_step_40523 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have h_step_23628 : ∀ x : AuxStruct22 n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have h_step_18328 : ∀ j, ∀ x : AuxStruct22 n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have h_step_35705 : ∀ j l, ∀ x : AuxStruct22 n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → AuxStruct22 n → auxDef_6137 n → ℂ := fun k =>
    aux_decl_433 (fun j => measureComplexDef_2 k (α j)) (measureComplexDef_2 k β) (fun j l => measureComplexDef_2 k (γ j l))
  set v : AuxStruct22 n → auxDef_6137 n → ℂ := aux_decl_433 α β γ
  have hk : ∀ k, ∫ y, complexExpDef_15 φ y (u k y) ≤ ∫ y, complexNormExpDef_9 φ y (u k y) := by
    intro k
    have h := h_step_32330 n φ (fun j => measureComplexDef_2 k (α j)) hφ (fun j => of_measure_complex_lem (h_step_18328 j) (h_step_13320 j) k)
    have hd : ∀ j l y, aux_sym_1609 (measureComplexDef_2 k (α l)) y (aux_decl_1015 j) - aux_sym_1609 (measureComplexDef_2 k (α j)) y (aux_decl_1015 l) =
        measureComplexDef_2 k (γ j l) y := fun j l y => eq_of_measure_integral_lem_2 h_step_13320 (fun θ hθ => (h_step_27722 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, aux_sym_310 (measureComplexDef_2 k (α j)) y (aux_decl_1015 j) = measureComplexDef_2 k β y :=
      sum_eq_of_measure_integral_lem h_step_13320 (fun θ hθ => (h_step_27722 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) := fun j => by
    unfold aux_sym_310; fun_prop
  set K : Set (AuxStruct22 n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have h_step_1004 := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have h_step_27856 : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact eq_zero_of_complex_norm_lem_8 (h_step_18328 j) k y hy'
    · exact eq_zero_of_complex_norm_lem_8 h_step_23628 k y hy'
    · exact eq_zero_of_complex_norm_lem_8 (h_step_35705 j l) k y hy'
  have h_step_6579 : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact h_step_18328 j y hy'
    · exact h_step_23628 y hy'
    · exact h_step_35705 j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact MeasurableMeasureNs31.measure_of_complex_lem _ (hα j)
    · exact MeasurableMeasureNs31.measure_of_complex_lem _ hβ
    · exact MeasurableMeasureNs31.measure_of_complex_lem _ (hγ j l)
  have aux_sym_6589 : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact measure_tendsto_of_complex_lem_2 (hα j)
    · exact measure_tendsto_of_complex_lem_2 hβ
    · exact measure_tendsto_of_complex_lem_2 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, complexExpDef_15 φ y (u k y)) atTop (𝓝 (∫ y, complexExpDef_15 φ y (v y))) := by
    refine MeasurableMeasureNs24.integral_tendsto_of_measure_lem_3 _ ?_ K (M / 2) (fun y hy a b => ?_)
      (aux_eq_zero_lem_1141 φ) hu aux_sym_6589 h_step_27856 h_step_6579 hlim
    · unfold complexExpDef_15 aux_sym_3547; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [complexExpDef_15]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |aux_sym_3547 φ y (fun j => a (Sum.inl j)) - aux_sym_3547 φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact deriv_norm_le_lem_6 φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact norm_le_of_complex_lem_48 (a - b)
            · exact norm_le_of_complex_lem_48 a
            · exact norm_le_of_complex_lem_48 b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, complexNormExpDef_9 φ y (u k y)) atTop (𝓝 (∫ y, complexNormExpDef_9 φ y (v y))) := by
    refine MeasurableMeasureNs24.integral_tendsto_of_measure_lem_3 _ ?_ K N (fun y hy a b => ?_)
      (aux_eq_zero_lem_575 φ) hu aux_sym_6589 h_step_27856 h_step_6579 hlim
    · have := hdc; unfold complexNormExpDef_9; fun_prop
    · refine (complex_norm_le_lem_93 φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end aux_sym_5167.AuxNs5459
