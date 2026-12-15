module
public import Proofs.ConvexMeasure.UpperHalfPlaneConvexMeasureEq
public import Proofs.ConvexMeasure.UpperHalfPlaneMatrixEq56

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory

private lemma measurable_log_prop_of_cont_lem {F : ℍ → ℂ} (hF : Continuous F) (k S : ℝ) :
    Measurable fun ζ ↦ ENNReal.ofReal (S - Real.log (mvpolyPolyExpDef k F ζ)) := by
  unfold mvpolyPolyExpDef
  have h1 : Measurable fun ζ : ℍ ↦ ‖F ζ‖ := hF.measurable.norm
  have h2 : Measurable fun ζ : ℍ ↦ ζ.im ^ k := continuous_im.measurable.pow_const k
  exact (measurable_const.sub (h1.mul h2).log).ennreal_ofReal

private lemma abs_eq_zero_of_diff_lem_2 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℍ}
    (hz : F z ≠ 0) : volume {w | F w = 0} = 0 := by
  set U : Set ℂ := {x | 0 < x.im} with h_step_hyp_7584
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ (F ∘ ofComplex) U :=
    (mdifferentiable_iff.1 hF).analyticOnNhd hU
  have coeff_ne_zero_of_val_lem : ∀ᶠ x in Filter.codiscreteWithin U, (F ∘ ofComplex) x ≠ 0 := by
    refine (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected).resolve_left fun h ↦ hz ?_
    simpa using h (show (z : ℂ) ∈ U from z.im_pos)
  have h_step_hyp_34084 : volume ({x | (F ∘ ofComplex) x ≠ 0}ᶜ ∩ U) = 0 := by
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) hU.measurableSet coeff_ne_zero_of_val_lem
    rwa [mem_ae_iff, Measure.restrict_apply' hU.measurableSet] at this
  have hsub : UpperHalfPlane.coe '' {w | F w = 0} ⊆ {x | (F ∘ ofComplex) x ≠ 0}ᶜ ∩ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw, w.im_pos⟩
  rw [volume_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [measurableEmbedding_coe.comap_apply]
  exact measure_mono_null hsub h_step_hyp_34084

theorem convex_measure_prop_of_diff_exp_lem {G : Type*} [Group G] [Fintype G]
    (π : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) {k ρ S : ℝ} {M : ℕ}
    (hF : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) (hk : 0 ≤ k) (hρ : 0 < ρ) (hM : 0 < M)
    (hequiv : ∀ g (γ : SL(2, ℤ)) z, mvpolyPolyExpDef k (F g) (γ • z) = mvpolyPolyExpDef k (F (g * π γ)) z)
    {g₀ : G} {z : ℍ} (hz : F g₀ z ≠ 0)
    (hS : ∀ ζ ∈ Metric.ball z ρ, mvpolyPolyExpDef k (F g₀) ζ ≤ Real.exp S)
    (h_card_hyp_132 : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ dist z (γ • coreArithmeticDef_1272) + 1 / 5 ≤ ρ) :
    ∃ w ∈ Metric.ball coreArithmeticDef_1272 (1 / 5), (∀ g, F g w ≠ 0) ∧
      ∑ g, (S - Real.log (mvpolyPolyExpDef k (F g) w)) ≤
      2 * (S - Real.log (mvpolyPolyExpDef k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2) / (M * (4 * Real.pi * Real.sinh (1 / 10) ^ 2)) := by
  classical
  have h_eq_hyp_7680 : volume (Metric.ball coreArithmeticDef_1272 (1 / 5)) =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (1 / 10) ^ 2) := by
    rw [convex_measure_eq_lem_56 coreArithmeticDef_1272 (by norm_num : (0 : ℝ) < 1 / 5)]
    norm_num
  have hA : 0 ≤ S - Real.log (mvpolyPolyExpDef k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2)) := by
    have hpos : 0 < mvpolyPolyExpDef k (F g₀) z :=
      mul_pos (norm_pos_iff.2 hz) (Real.rpow_pos_of_pos z.im_pos k)
    have h1 : Real.log (mvpolyPolyExpDef k (F g₀) z) ≤ S :=
      (Real.log_le_iff_le_exp hpos).2 (hS z (Metric.mem_ball_self hρ))
    have h2 : 0 ≤ Real.log (Real.cosh (ρ / 2)) := Real.log_nonneg (Real.one_le_cosh _)
    have : 0 ≤ 2 * k * Real.log (Real.cosh (ρ / 2)) := by positivity
    linarith
  set U : G → ℍ → ENNReal := fun g ζ ↦ ENNReal.ofReal (S - Real.log (mvpolyPolyExpDef k (F g) ζ))
    with hU
  have h_step_hyp_16730 : ∀ g, Measurable (U g) := fun g ↦
    measurable_log_prop_of_cont_lem (hF g).continuous k S
  set D := Metric.ball coreArithmeticDef_1272 (1 / 5 : ℝ)
  set A := S - Real.log (mvpolyPolyExpDef k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2))
  set h_eq_hyp_3156 := 4 * Real.pi * Real.sinh (ρ / 2) ^ 2
  set matrix_linear_prop_of_sum_lem_66 := 4 * Real.pi * Real.sinh (1 / 10) ^ 2
  have h_eq_hyp_1394 : 0 ≤ h_eq_hyp_3156 := by positivity
  have h_step_hyp_26468 : 0 < matrix_linear_prop_of_sum_lem_66 := by
    have := Real.sinh_pos_iff.2 (by norm_num : (0 : ℝ) < 1 / 10)
    positivity
  choose t h_le_hyp_4090 ht using h_card_hyp_132
  have key : (M : ENNReal) * ∫⁻ ζ in D, ∑ g, U g ζ ≤ 2 * ENNReal.ofReal (A * h_eq_hyp_3156) := by
    have hdisj : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint t := by
      intro a _ b _ hab
      exact Finset.disjoint_left.2 fun γ ha hb ↦ hab ((ht a γ ha).1.symm.trans (ht b γ hb).1)
    have h1 := sum_integral_le_lem_16 (Finset.univ.biUnion t) (z := z) (ρ := ρ)
      (fun γ hγ ↦ by
        obtain ⟨h, -, hγ⟩ := Finset.mem_biUnion.1 hγ
        exact (ht h γ hγ).2) (U g₀)
    have h2 := log_integral_le_of_diff_exp_lem_2 (hF g₀) hk hz hρ hS
    rw [Finset.sum_biUnion hdisj] at h1
    calc (M : ENNReal) * ∫⁻ ζ in D, ∑ g, U g ζ
        = ∑ h, (M : ENNReal) * ∫⁻ ζ in D, U (g₀ * h) ζ := by
          rw [lintegral_finsetSum _ fun g _ ↦ h_step_hyp_16730 g, Finset.mul_sum]
          exact (Equiv.sum_comp (Equiv.mulLeft g₀) fun g ↦ (M : ENNReal) * ∫⁻ ζ in D, U g ζ).symm
      _ ≤ ∑ h, ∑ γ ∈ t h, ∫⁻ ζ in D, U g₀ (γ • ζ) := by
          gcongr with h
          have hγ : ∀ γ ∈ t h, ∫⁻ ζ in D, U g₀ (γ • ζ) = ∫⁻ ζ in D, U (g₀ * h) ζ := by
            intro γ hγ
            refine lintegral_congr fun ζ ↦ ?_
            simp only [hU, hequiv, (ht h γ hγ).1]
          rw [Finset.sum_congr rfl hγ, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast h_le_hyp_4090 h
      _ ≤ 2 * ∫⁻ ζ in Metric.ball z ρ, U g₀ ζ := h1
      _ ≤ 2 * ENNReal.ofReal (A * h_eq_hyp_3156) := by gcongr
  have h_finrank_ne_zero_hyp_2 : volume D ≠ 0 := by rw [h_eq_hyp_7680]; exact (ENNReal.ofReal_pos.2 h_step_hyp_26468).ne'
  have h_step_hyp_874 : volume D ≠ ⊤ := by rw [h_eq_hyp_7680]; exact ENNReal.ofReal_ne_top
  have hsurj : ∀ g, ∃ γ : SL(2, ℤ), π γ = g := fun g ↦ by
    obtain ⟨γ, hγ⟩ := Finset.card_pos.1 (hM.trans_le (h_le_hyp_4090 g))
    exact ⟨γ, (ht g γ hγ).1⟩
  have IsConvexMeasureExistsPred82 : ∀ g, volume {w | F g w = 0} = 0 := by
    intro g
    obtain ⟨γ, hγ⟩ := hsurj (g₀⁻¹ * g)
    refine abs_eq_zero_of_diff_lem_2 (hF g) (z := γ⁻¹ • z) fun h ↦ hz ?_
    have heq := hequiv g₀ γ (γ⁻¹ • z)
    rw [smul_inv_smul, hγ, mul_inv_cancel_left] at heq
    have h0 : ‖F g₀ z‖ * z.im ^ k = 0 := by
      have := heq.trans (by rw [mvpolyPolyExpDef, h, norm_zero, zero_mul])
      simpa [mvpolyPolyExpDef] using this
    exact norm_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (Real.rpow_pos_of_pos z.im_pos k).ne')
  have h_step_hyp_31520 : volume {w | ∃ g, F g w = 0} = 0 := by
    rw [Set.ofPred_exists]
    exact measure_iUnion_null IsConvexMeasureExistsPred82
  have hpos := measure_le_setLAverage_pos (f := fun ζ ↦ ∑ g, U g ζ) h_finrank_ne_zero_hyp_2 h_step_hyp_874
    (Finset.measurable_sum Finset.univ fun g _ ↦ h_step_hyp_16730 g).aemeasurable
  rw [← measure_sdiff_null h_step_hyp_31520] at hpos
  obtain ⟨w, ⟨h_mem_hyp_2902, hw⟩, hw0⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨w, h_mem_hyp_2902, fun g hg ↦ hw0 ⟨g, hg⟩, ?_⟩
  rw [setLAverage_eq, h_eq_hyp_7680] at hw
  set I := ∫⁻ ζ in D, ∑ g, U g ζ
  have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_step_hyp_44902 : 2 * ENNReal.ofReal (A * h_eq_hyp_3156) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hI : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top h_step_hyp_44902 (le_trans ?_ key)
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hM)
  have h_step_hyp_62788 : (M : ℝ) * I.toReal ≤ 2 * (A * h_eq_hyp_3156) := by
    have := ENNReal.toReal_mono h_step_hyp_44902 key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (mul_nonneg hA h_eq_hyp_1394), ENNReal.toReal_ofNat] at this
  have hwr : (∑ g, U g w).toReal ≤ I.toReal / matrix_linear_prop_of_sum_lem_66 := by
    have := ENNReal.toReal_mono (ENNReal.div_ne_top hI (ENNReal.ofReal_pos.2 h_step_hyp_26468).ne') hw
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal h_step_hyp_26468.le] at this
  have hsum : ∑ g, (S - Real.log (mvpolyPolyExpDef k (F g) w)) ≤ (∑ g, U g w).toReal := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_le_sum fun g _ ↦ (le_max_left _ _).trans_eq ENNReal.toReal_ofReal'.symm
  refine hsum.trans (hwr.trans ?_)
  rw [div_le_div_iff₀ h_step_hyp_26468 (mul_pos h_lt_hyp_2154 h_step_hyp_26468)]
  nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_62788 h_step_hyp_26468.le]

end UpperHalfPlane

