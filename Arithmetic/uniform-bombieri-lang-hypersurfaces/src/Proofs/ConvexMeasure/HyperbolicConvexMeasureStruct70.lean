import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1710ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs452NormLeAbsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs586MeasurableIntegralLe

noncomputable section

namespace Arithmetic2.Hyperbolic

open MeasureTheory Metric Set Filter Topology Complex ContinuousLinearMap
open scoped ContDiff Convolution

private abbrev ConvexMeasureStruct70 (n : ℕ) : Type := Fin n ⊕ Unit ⊕ Fin n × Fin n

private def deriv_supp_norm_eq_zero_lem (n k : ℕ) : ContDiffBump (0 : Space2 n) where
  rIn := 1 / (k + 2)
  rOut := 2 / (k + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by gcongr; norm_num

private def IsConvexMeasureLePred76 {n : ℕ} (k : ℕ) (f : Space2 n → ℂ) : Space2 n → ℂ :=
  (deriv_supp_norm_eq_zero_lem n k).normed volume ⋆[lsmul ℝ ℝ, volume] f

private lemma norm_eq_zero_lem_32 {n : ℕ} (k : ℕ) : (deriv_supp_norm_eq_zero_lem n k).rOut ≤ 1 := by
  show 2 / ((k : ℝ) + 2) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

private lemma convex_measure_eq_zero_of_norm_lem {n : ℕ} (k : ℕ) (t : Space2 n) (ht : 1 ≤ ‖t‖) :
    (deriv_supp_norm_eq_zero_lem n k).normed volume t = 0 := by
  have h : t ∉ Function.support ((deriv_supp_norm_eq_zero_lem n k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, not_lt]
    exact (norm_eq_zero_lem_32 k).trans ht
  simpa using h

private lemma convex_measure_eq_zero_of_norm_lem_6 {n : ℕ} {f : Space2 n → ℂ} {R : ℝ} (hf : ∀ x : Space2 n, R < ‖x‖ → f x = 0)
    (k : ℕ) (y : Space2 n) (hy : R + 1 < ‖y‖) : IsConvexMeasureLePred76 k f y = 0 :=
  ConvexMeasureNs1710.convex_measure_eq_zero_of_norm_lem_2 (convex_measure_eq_zero_of_norm_lem k) hf y hy

private lemma convex_measure_prop_of_integrable_norm_lem {n : ℕ} {f : Space2 n → ℂ} {R : ℝ} (hf : ∀ x : Space2 n, R < ‖x‖ → f x = 0)
    (hl : LocallyIntegrable f volume) (k : ℕ) : IsSuppSubsetPred4 univ (IsConvexMeasureLePred76 k f) := by
  refine ⟨ConvexMeasureNs1710.convex_measure_prop_of_integrable_lem ((deriv_supp_norm_eq_zero_lem n k).contDiff_normed (μ := volume))
    ((deriv_supp_norm_eq_zero_lem n k).hasCompactSupport_normed (μ := volume)) hl, ?_, subset_univ _⟩
  refine HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun y hy => ?_
  exact convex_measure_eq_zero_of_norm_lem_6 hf k y (by simpa using hy)

private lemma tendsto_eq_lem_536 {n : ℕ} {f : Space2 n → ℂ} (hf : MemLp f 2) :
    Tendsto (fun k => eLpNorm (fun y => IsConvexMeasureLePred76 k f y - f y) 2 volume) atTop (𝓝 0) := by
  refine ConvexMeasureNs586.tendsto_eq_lem_54 (K := 2) ?_ (fun k => ?_) hf
  · have : Tendsto (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact this
  · show 2 / ((k : ℝ) + 2) ≤ 2 * (1 / ((k : ℝ) + 2))
    rw [mul_one_div]

private lemma sum_eq_of_integrable_lem {n : ℕ} {α : Fin n → Space2 n → ℂ} {β : Space2 n → ℂ}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, IsSuppSubsetPred4 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α j y * derivDef_8 θ y (convexMeasureDef_898 j))
    (k : ℕ) (y : Space2 n) : ∑ j, derivDef_8 (IsConvexMeasureLePred76 k (α j)) y (convexMeasureDef_898 j) = IsConvexMeasureLePred76 k β y := by
  have hθ := ConvexMeasureNs1710.convex_measure_eq_lem_6574 ((deriv_supp_norm_eq_zero_lem n k).contDiff_normed (μ := volume))
    ((deriv_supp_norm_eq_zero_lem n k).hasCompactSupport_normed (μ := volume)) y
  simp only [IsConvexMeasureLePred76, ConvexMeasureNs1710.integral_eq_of_integrable_lem_14 ((deriv_supp_norm_eq_zero_lem n k).contDiff_normed (μ := volume))
    ((deriv_supp_norm_eq_zero_lem n k).hasCompactSupport_normed (μ := volume)) (hα _), ConvexMeasureNs1710.integral_eq_lem_148,
    hw _ hθ]
  rw [integral_finsetSum _ fun j _ => ConvexMeasureNs1710.integrable_eq_lem_26 (hα j) hθ _,
    Finset.sum_neg_distrib]

private lemma convex_measure_eq_of_integrable_integral_lem_2 {n : ℕ} {α : Fin n → Space2 n → ℂ} {g : Space2 n → ℂ} {j l : Fin n}
    (hα : ∀ j, LocallyIntegrable (α j) volume)
    (hw : ∀ θ, IsSuppSubsetPred4 univ θ → ∫ y, g y * θ y = -∫ y, (α l y * derivDef_32 θ y (convexMeasureDef_898 j) - α j y * derivDef_32 θ y (convexMeasureDef_898 l)))
    (k : ℕ) (y : Space2 n) :
    derivDef_32 (IsConvexMeasureLePred76 k (α l)) y (convexMeasureDef_898 j) - derivDef_32 (IsConvexMeasureLePred76 k (α j)) y (convexMeasureDef_898 l) = IsConvexMeasureLePred76 k g y := by
  have hθ := ConvexMeasureNs1710.convex_measure_eq_lem_6574 ((deriv_supp_norm_eq_zero_lem n k).contDiff_normed (μ := volume))
    ((deriv_supp_norm_eq_zero_lem n k).hasCompactSupport_normed (μ := volume)) y
  simp only [IsConvexMeasureLePred76, ConvexMeasureNs1710.integral_eq_of_integrable_lem_22 ((deriv_supp_norm_eq_zero_lem n k).contDiff_normed (μ := volume))
    ((deriv_supp_norm_eq_zero_lem n k).hasCompactSupport_normed (μ := volume)) (hα _), ConvexMeasureNs1710.integral_eq_lem_148,
    hw _ hθ]
  rw [integral_sub (ConvexMeasureNs1710.integrable_eq_lem_22 (hα l) hθ _)
    (ConvexMeasureNs1710.integrable_eq_lem_22 (hα j) hθ _)]
  ring

private lemma norm_abs_le_lem_158 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |B a a - B b b| ≤ ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  have h : B a a - B b b = B (a - b) a + B b (a - b) := by simp only [map_sub, sub_apply]; ring
  rw [h]
  calc |B (a - b) a + B b (a - b)| ≤ |B (a - b) a| + |B b (a - b)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖a - b‖ * ‖a‖ + ‖B‖ * ‖b‖ * ‖a - b‖ := by
        gcongr
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
        · exact (Real.norm_eq_abs _).symm.le.trans (B.le_opNorm₂ _ _)
    _ = ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_abs_le_lem_150 (p q : ℂ) : |‖p‖ ^ 2 - ‖q‖ ^ 2| ≤ ‖p - q‖ * (‖p‖ + ‖q‖) := by
  have h : ‖p‖ ^ 2 - ‖q‖ ^ 2 = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖p‖ + ‖q‖)]
  gcongr
  exact abs_norm_sub_norm_le p q

private def expDef_40 {n : ℕ} (φ : Space2 n → ℝ) (y : Space2 n) (w : ConvexMeasureStruct70 n → ℂ) : ℝ :=
  derivDef_60 φ y (fun j => w (Sum.inl j)) * Real.exp (-φ y)

private def expNormSumDef_2 {n : ℕ} (φ : Space2 n → ℝ) (y : Space2 n) (w : ConvexMeasureStruct70 n → ℂ) : ℝ :=
  (‖w (Sum.inr (Sum.inl ())) - ∑ j, derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * w (Sum.inl j)‖ ^ 2 +
    (∑ j, ∑ l, ‖w (Sum.inr (Sum.inr (j, l)))‖ ^ 2) / 2) * Real.exp (-φ y)

private def mvpoly_poly_ideal_eq_lem_2 {n : ℕ} (α : Fin n → Space2 n → ℂ) (β : Space2 n → ℂ) (γ : Fin n → Fin n → Space2 n → ℂ)
    (y : Space2 n) : ConvexMeasureStruct70 n → ℂ :=
  Sum.elim (fun j => α j y) (Sum.elim (fun _ => β y) (fun p => γ p.1 p.2 y))

private lemma deriv_norm_abs_le_lem_4 {n : ℕ} (f : Space2 n → ℝ) (y a b : Space2 n) :
    |derivDef_60 f y a - derivDef_60 f y b| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set B := fderiv ℝ (fderiv ℝ f) y
  have hI : ∀ x : Space2 n, ‖I • x‖ = ‖x‖ := fun x => by rw [norm_smul, Complex.norm_I, one_mul]
  have h1 := norm_abs_le_lem_158 B a b
  have h2 := norm_abs_le_lem_158 B (I • a) (I • b)
  rw [← smul_sub, hI, hI, hI] at h2
  have h : derivDef_60 f y a - derivDef_60 f y b = ((B a a - B b b) + (B (I • a) (I • a) - B (I • b) (I • b))) / 4 := by
    simp only [derivDef_60, B]; ring
  rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B a a - B b b + (B (I • a) (I • a) - B (I • b) (I • b))| / 4
      ≤ (|B a a - B b b| + |B (I • a) (I • a) - B (I • b) (I • b)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ (‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖)) + ‖B‖ * (‖a - b‖ * (‖a‖ + ‖b‖))) / 4 := by gcongr
    _ = ‖B‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring

private lemma norm_sum_le_lem_40 {n : ℕ} (w : ConvexMeasureStruct70 n → ℂ) : ‖fun j => w (Sum.inl j)‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => norm_le_pi_norm w (Sum.inl j)

private lemma norm_sum_le_lem_92 {n : ℕ} (d : Fin n → ℂ) (w : ConvexMeasureStruct70 n → ℂ) :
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

private lemma exp_norm_abs_le_lem_24 {n : ℕ} (φ : Space2 n → ℝ) (y : Space2 n) (a b : ConvexMeasureStruct70 n → ℂ) :
    |expNormSumDef_2 φ y a - expNormSumDef_2 φ y b| ≤ ((1 + ∑ j, ‖derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j)‖) ^ 2 +
      (n : ℝ) * n / 2) * Real.exp (-φ y) * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
  set d : Fin n → ℂ := fun j => derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j)
  set S := ∑ j, ‖d j‖
  set L : (ConvexMeasureStruct70 n → ℂ) → ℂ := fun w => w (Sum.inr (Sum.inl ())) - ∑ j, d j * w (Sum.inl j)
  have hL : L a - L b = L (a - b) := by
    simp only [L, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hX : |‖L a‖ ^ 2 - ‖L b‖ ^ 2| ≤ (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (norm_abs_le_lem_150 _ _).trans ?_
    rw [hL]
    calc ‖L (a - b)‖ * (‖L a‖ + ‖L b‖) ≤ ((1 + S) * ‖a - b‖) * ((1 + S) * ‖a‖ + (1 + S) * ‖b‖) := by
          gcongr
          · exact norm_sum_le_lem_92 d _
          · exact norm_sum_le_lem_92 d _
          · exact norm_sum_le_lem_92 d _
      _ = (1 + S) ^ 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
  have hY : |∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)| ≤
      (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)|
        ≤ ∑ j : Fin n, ∑ l : Fin n, ‖a - b‖ * (‖a‖ + ‖b‖) := by
          gcongr with j
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          refine (norm_abs_le_lem_150 _ _).trans ?_
          gcongr
          · exact norm_le_pi_norm (a - b) _
          · exact norm_le_pi_norm a _
          · exact norm_le_pi_norm b _
      _ = (n : ℝ) * n * (‖a - b‖ * (‖a‖ + ‖b‖)) := by simp [Finset.sum_const]; ring
  have h : expNormSumDef_2 φ y a - expNormSumDef_2 φ y b = ((‖L a‖ ^ 2 - ‖L b‖ ^ 2) +
      (∑ j, ∑ l, (‖a (Sum.inr (Sum.inr (j, l)))‖ ^ 2 - ‖b (Sum.inr (Sum.inr (j, l)))‖ ^ 2)) / 2) *
        Real.exp (-φ y) := by
    simp only [expNormSumDef_2, L, d, Finset.sum_sub_distrib]; ring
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

private lemma convex_measure_eq_zero_lem_608 {n : ℕ} (φ : Space2 n → ℝ) (y : Space2 n) : expDef_40 φ y 0 = 0 := by
  have h : (fun j : Fin n => (0 : ConvexMeasureStruct70 n → ℂ) (Sum.inl j)) = 0 := rfl
  simp only [expDef_40, h, derivDef_60, smul_zero, map_zero, add_zero, zero_div, zero_mul]

private lemma convex_measure_eq_zero_lem_310 {n : ℕ} (φ : Space2 n → ℝ) (y : Space2 n) : expNormSumDef_2 φ y 0 = 0 := by
  simp [expNormSumDef_2]

theorem integrable_eq_lem_2 : IsCoreArithmeticEqPred1546 := by
  intro _ h_scheme_hyp_30 n φ α β γ R hφ hα hβ hγ hsupp h_integral_hyp_28
  have h_step_hyp_15086 : ∀ j, LocallyIntegrable (α j) volume := fun j => (hα j).locallyIntegrable (by norm_num)
  have h_integrable_hyp_10 : LocallyIntegrable β volume := hβ.locallyIntegrable (by norm_num)
  have h_ne_zero_hyp_1462 : ∀ j l, LocallyIntegrable (γ j l) volume := fun j l => (hγ j l).locallyIntegrable (by norm_num)
  have h_step_hyp_26708 : ∀ x : Space2 n, R < ‖x‖ → β x = 0 := fun x hx => (hsupp x hx).1
  have h_step_hyp_20712 : ∀ j, ∀ x : Space2 n, R < ‖x‖ → α j x = 0 := fun j x hx => ((hsupp x hx).2 j).1
  have h_step_hyp_40438 : ∀ j l, ∀ x : Space2 n, R < ‖x‖ → γ j l x = 0 := fun j l x hx => ((hsupp x hx).2 j).2 l
  set u : ℕ → Space2 n → ConvexMeasureStruct70 n → ℂ := fun k =>
    mvpoly_poly_ideal_eq_lem_2 (fun j => IsConvexMeasureLePred76 k (α j)) (IsConvexMeasureLePred76 k β) (fun j l => IsConvexMeasureLePred76 k (γ j l))
  set v : Space2 n → ConvexMeasureStruct70 n → ℂ := mvpoly_poly_ideal_eq_lem_2 α β γ
  have hk : ∀ k, ∫ y, expDef_40 φ y (u k y) ≤ ∫ y, expNormSumDef_2 φ y (u k y) := by
    intro k
    have h := h_scheme_hyp_30 n φ (fun j => IsConvexMeasureLePred76 k (α j)) hφ (fun j => convex_measure_prop_of_integrable_norm_lem (h_step_hyp_20712 j) (h_step_hyp_15086 j) k)
    have hd : ∀ j l y, derivDef_32 (IsConvexMeasureLePred76 k (α l)) y (convexMeasureDef_898 j) - derivDef_32 (IsConvexMeasureLePred76 k (α j)) y (convexMeasureDef_898 l) =
        IsConvexMeasureLePred76 k (γ j l) y := fun j l y => convex_measure_eq_of_integrable_integral_lem_2 h_step_hyp_15086 (fun θ hθ => (h_integral_hyp_28 θ hθ).2 j l) k y
    have hs : ∀ y, ∑ j, derivDef_8 (IsConvexMeasureLePred76 k (α j)) y (convexMeasureDef_898 j) = IsConvexMeasureLePred76 k β y :=
      sum_eq_of_integrable_lem h_step_hyp_15086 (fun θ hθ => (h_integral_hyp_28 θ hθ).1) k
    simp only [Finset.sum_sub_distrib, hs, hd] at h
    exact h
  have hφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hφc : Continuous (fderiv ℝ (fun z => (φ z : ℂ))) :=
    (ofRealCLM.contDiff.comp hφ).continuous_fderiv (by simp)
  have hdc : ∀ j, Continuous fun y => derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) := fun j => by
    unfold derivDef_8; fun_prop
  set K : Set (Space2 n) := closedBall 0 (R + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (R + 1)
  have h_ne_zero_hyp_34 := hφ.continuous
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y)) (by fun_prop)
  obtain ⟨N, hN⟩ := hKc.exists_bound_of_continuousOn
    (f := fun y => ((1 + ∑ j, ‖derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j)‖) ^ 2 + (n : ℝ) * n / 2) *
      Real.exp (-φ y)) (by fun_prop)
  have h_step_hyp_31588 : ∀ k, ∀ y ∉ K, u k y = 0 := fun k y hy => by
    have hy' : R + 1 < ‖y‖ := by simpa [K] using hy
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact convex_measure_eq_zero_of_norm_lem_6 (h_step_hyp_20712 j) k y hy'
    · exact convex_measure_eq_zero_of_norm_lem_6 h_step_hyp_26708 k y hy'
    · exact convex_measure_eq_zero_of_norm_lem_6 (h_step_hyp_40438 j l) k y hy'
  have h_step_hyp_7498 : ∀ y ∉ K, v y = 0 := fun y hy => by
    have hy' : R < ‖y‖ := by have : R + 1 < ‖y‖ := by simpa [K] using hy
                             linarith
    funext i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact h_step_hyp_20712 j y hy'
    · exact h_step_hyp_26708 y hy'
    · exact h_step_hyp_40438 j l y hy'
  have hu : ∀ k i, MemLp (fun y => u k y i) 2 := fun k i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact ConvexMeasureNs586.convex_measure_prop_lem_688 _ (hα j)
    · exact ConvexMeasureNs586.convex_measure_prop_lem_688 _ hβ
    · exact ConvexMeasureNs586.convex_measure_prop_lem_688 _ (hγ j l)
  have core_arithmetic_eq_lem_15176 : ∀ i, MemLp (fun y => v y i) 2 := fun i => by
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact hα j
    · exact hβ
    · exact hγ j l
  have hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
    intro i
    rcases i with j | ⟨⟩ | ⟨j, l⟩
    · exact tendsto_eq_lem_536 (hα j)
    · exact tendsto_eq_lem_536 hβ
    · exact tendsto_eq_lem_536 (hγ j l)
  have hL : Tendsto (fun k => ∫ y, expDef_40 φ y (u k y)) atTop (𝓝 (∫ y, expDef_40 φ y (v y))) := by
    refine ConvexMeasureNs452.convex_measure_prop_of_cont_tendsto_lem _ ?_ K (M / 2) (fun y hy a b => ?_)
      (convex_measure_eq_zero_lem_608 φ) hu core_arithmetic_eq_lem_15176 h_step_hyp_31588 h_step_hyp_7498 hlim
    · unfold expDef_40 derivDef_60; fun_prop
    · have hB := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      simp only [expDef_40]
      rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |derivDef_60 φ y (fun j => a (Sum.inl j)) - derivDef_60 φ y (fun j => b (Sum.inl j))| * Real.exp (-φ y)
          ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖(fun j => a (Sum.inl j)) - fun j => b (Sum.inl j)‖ *
              (‖fun j => a (Sum.inl j)‖ + ‖fun j => b (Sum.inl j)‖)) * Real.exp (-φ y) := by
            gcongr; exact deriv_norm_abs_le_lem_4 φ y _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ φ) y‖ / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) * Real.exp (-φ y) := by
            gcongr
            · exact norm_sum_le_lem_40 (a - b)
            · exact norm_sum_le_lem_40 a
            · exact norm_sum_le_lem_40 b
        _ = ‖fderiv ℝ (fderiv ℝ φ) y‖ * Real.exp (-φ y) / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by ring
        _ ≤ M / 2 * (‖a - b‖ * (‖a‖ + ‖b‖)) := by gcongr
  have hR : Tendsto (fun k => ∫ y, expNormSumDef_2 φ y (u k y)) atTop (𝓝 (∫ y, expNormSumDef_2 φ y (v y))) := by
    refine ConvexMeasureNs452.convex_measure_prop_of_cont_tendsto_lem _ ?_ K N (fun y hy a b => ?_)
      (convex_measure_eq_zero_lem_310 φ) hu core_arithmetic_eq_lem_15176 h_step_hyp_31588 h_step_hyp_7498 hlim
    · have := hdc; unfold expNormSumDef_2; fun_prop
    · refine (exp_norm_abs_le_lem_24 φ y a b).trans ?_
      have hB := hN y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hB
      gcongr
  exact le_of_tendsto_of_tendsto' hL hR hk

end Arithmetic2.Hyperbolic
