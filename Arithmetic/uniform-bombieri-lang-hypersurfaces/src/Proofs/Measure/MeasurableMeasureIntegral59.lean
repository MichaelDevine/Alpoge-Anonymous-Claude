module
public import Proofs.Measure.MeasurableMeasureIntegralEq32
public import Proofs.Measure.MeasurableMeasureIntegralEq33

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory

private lemma measurable_log_of_complex_lem {F : ℍ → ℂ} (hF : Continuous F) (k S : ℝ) :
    Measurable fun ζ ↦ ENNReal.ofReal (S - Real.log (aux_sym_6391 k F ζ)) := by
  unfold aux_sym_6391
  have h1 : Measurable fun ζ : ℍ ↦ ‖F ζ‖ := hF.measurable.norm
  have h2 : Measurable fun ζ : ℍ ↦ ζ.im ^ k := continuous_im.measurable.pow_const k
  exact (measurable_const.sub (h1.mul h2).log).ennreal_ofReal

private lemma measure_eq_zero_of_complex_lem_2 {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℍ}
    (hz : F z ≠ 0) : volume {w | F w = 0} = 0 := by
  set U : Set ℂ := {x | 0 < x.im} with h_step_6651
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ (F ∘ ofComplex) U :=
    (mdifferentiable_iff.1 hF).analyticOnNhd hU
  have aux_sym_8036 : ∀ᶠ x in Filter.codiscreteWithin U, (F ∘ ofComplex) x ≠ 0 := by
    refine (han.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected).resolve_left fun h ↦ hz ?_
    simpa using h (show (z : ℂ) ∈ U from z.im_pos)
  have h_step_30039 : volume ({x | (F ∘ ofComplex) x ≠ 0}ᶜ ∩ U) = 0 := by
    have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) hU.measurableSet aux_sym_8036
    rwa [mem_ae_iff, Measure.restrict_apply' hU.measurableSet] at this
  have hsub : UpperHalfPlane.coe '' {w | F w = 0} ⊆ {x | (F ∘ ofComplex) x ≠ 0}ᶜ ∩ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw, w.im_pos⟩
  rw [volume_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [measurableEmbedding_coe.comap_apply]
  exact measure_mono_null hsub h_step_30039

theorem dist_log_ne_zero_of_complex_lem {G : Type*} [Group G] [Fintype G]
    (π : SL(2, ℤ) →* G) (F : G → ℍ → ℂ) {k ρ S : ℝ} {M : ℕ}
    (hF : ∀ g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F g)) (hk : 0 ≤ k) (hρ : 0 < ρ) (hM : 0 < M)
    (hequiv : ∀ g (γ : SL(2, ℤ)) z, aux_sym_6391 k (F g) (γ • z) = aux_sym_6391 k (F (g * π γ)) z)
    {g₀ : G} {z : ℍ} (hz : F g₀ z ≠ 0)
    (hS : ∀ ζ ∈ Metric.ball z ρ, aux_sym_6391 k (F g₀) ζ ≤ Real.exp S)
    (h_step_40890 : ∀ h : G, ∃ t : Finset SL(2, ℤ), M ≤ t.card ∧
      ∀ γ ∈ t, π γ = h ∧ dist z (γ • complexDef_263) + 1 / 5 ≤ ρ) :
    ∃ w ∈ Metric.ball complexDef_263 (1 / 5), (∀ g, F g w ≠ 0) ∧
      ∑ g, (S - Real.log (aux_sym_6391 k (F g) w)) ≤
      2 * (S - Real.log (aux_sym_6391 k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2))) *
        (4 * Real.pi * Real.sinh (ρ / 2) ^ 2) / (M * (4 * Real.pi * Real.sinh (1 / 10) ^ 2)) := by
  classical
  have h_step_44010 : volume (Metric.ball complexDef_263 (1 / 5)) =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (1 / 10) ^ 2) := by
    rw [measure_dist_eq_lem complexDef_263 (by norm_num : (0 : ℝ) < 1 / 5)]
    norm_num
  have hA : 0 ≤ S - Real.log (aux_sym_6391 k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2)) := by
    have hpos : 0 < aux_sym_6391 k (F g₀) z :=
      mul_pos (norm_pos_iff.2 hz) (Real.rpow_pos_of_pos z.im_pos k)
    have h1 : Real.log (aux_sym_6391 k (F g₀) z) ≤ S :=
      (Real.log_le_iff_le_exp hpos).2 (hS z (Metric.mem_ball_self hρ))
    have h2 : 0 ≤ Real.log (Real.cosh (ρ / 2)) := Real.log_nonneg (Real.one_le_cosh _)
    have : 0 ≤ 2 * k * Real.log (Real.cosh (ρ / 2)) := by positivity
    linarith
  set U : G → ℍ → ENNReal := fun g ζ ↦ ENNReal.ofReal (S - Real.log (aux_sym_6391 k (F g) ζ))
    with hU
  have h_step_14736 : ∀ g, Measurable (U g) := fun g ↦
    measurable_log_of_complex_lem (hF g).continuous k S
  set D := Metric.ball complexDef_263 (1 / 5 : ℝ)
  set A := S - Real.log (aux_sym_6391 k (F g₀) z) + 2 * k * Real.log (Real.cosh (ρ / 2))
  set h_step_18032 := 4 * Real.pi * Real.sinh (ρ / 2) ^ 2
  set aux_sym_5726 := 4 * Real.pi * Real.sinh (1 / 10) ^ 2
  have h_step_8067 : 0 ≤ h_step_18032 := by positivity
  have h_step_23407 : 0 < aux_sym_5726 := by
    have := Real.sinh_pos_iff.2 (by norm_num : (0 : ℝ) < 1 / 10)
    positivity
  choose t h_step_14942 ht using h_step_40890
  have key : (M : ENNReal) * ∫⁻ ζ in D, ∑ g, U g ζ ≤ 2 * ENNReal.ofReal (A * h_step_18032) := by
    have hdisj : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint t := by
      intro a _ b _ hab
      exact Finset.disjoint_left.2 fun γ ha hb ↦ hab ((ht a γ ha).1.symm.trans (ht b γ hb).1)
    have h1 := integral_dist_le_of_ennreal_lem (Finset.univ.biUnion t) (z := z) (ρ := ρ)
      (fun γ hγ ↦ by
        obtain ⟨h, -, hγ⟩ := Finset.mem_biUnion.1 hγ
        exact (ht h γ hγ).2) (U g₀)
    have h2 := integral_dist_le_of_complex_lem_5 (hF g₀) hk hz hρ hS
    rw [Finset.sum_biUnion hdisj] at h1
    calc (M : ENNReal) * ∫⁻ ζ in D, ∑ g, U g ζ
        = ∑ h, (M : ENNReal) * ∫⁻ ζ in D, U (g₀ * h) ζ := by
          rw [lintegral_finsetSum _ fun g _ ↦ h_step_14736 g, Finset.mul_sum]
          exact (Equiv.sum_comp (Equiv.mulLeft g₀) fun g ↦ (M : ENNReal) * ∫⁻ ζ in D, U g ζ).symm
      _ ≤ ∑ h, ∑ γ ∈ t h, ∫⁻ ζ in D, U g₀ (γ • ζ) := by
          gcongr with h
          have hγ : ∀ γ ∈ t h, ∫⁻ ζ in D, U g₀ (γ • ζ) = ∫⁻ ζ in D, U (g₀ * h) ζ := by
            intro γ hγ
            refine lintegral_congr fun ζ ↦ ?_
            simp only [hU, hequiv, (ht h γ hγ).1]
          rw [Finset.sum_congr rfl hγ, Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast h_step_14942 h
      _ ≤ 2 * ∫⁻ ζ in Metric.ball z ρ, U g₀ ζ := h1
      _ ≤ 2 * ENNReal.ofReal (A * h_step_18032) := by gcongr
  have h_step_31870 : volume D ≠ 0 := by rw [h_step_44010]; exact (ENNReal.ofReal_pos.2 h_step_23407).ne'
  have h_step_720 : volume D ≠ ⊤ := by rw [h_step_44010]; exact ENNReal.ofReal_ne_top
  have hsurj : ∀ g, ∃ γ : SL(2, ℤ), π γ = g := fun g ↦ by
    obtain ⟨γ, hγ⟩ := Finset.card_pos.1 (hM.trans_le (h_step_14942 g))
    exact ⟨γ, (ht g γ hγ).1⟩
  have aux_sym_5944 : ∀ g, volume {w | F g w = 0} = 0 := by
    intro g
    obtain ⟨γ, hγ⟩ := hsurj (g₀⁻¹ * g)
    refine measure_eq_zero_of_complex_lem_2 (hF g) (z := γ⁻¹ • z) fun h ↦ hz ?_
    have heq := hequiv g₀ γ (γ⁻¹ • z)
    rw [smul_inv_smul, hγ, mul_inv_cancel_left] at heq
    have h0 : ‖F g₀ z‖ * z.im ^ k = 0 := by
      have := heq.trans (by rw [aux_sym_6391, h, norm_zero, zero_mul])
      simpa [aux_sym_6391] using this
    exact norm_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (Real.rpow_pos_of_pos z.im_pos k).ne')
  have h_step_27802 : volume {w | ∃ g, F g w = 0} = 0 := by
    rw [Set.ofPred_exists]
    exact measure_iUnion_null aux_sym_5944
  have hpos := measure_le_setLAverage_pos (f := fun ζ ↦ ∑ g, U g ζ) h_step_31870 h_step_720
    (Finset.measurable_sum Finset.univ fun g _ ↦ h_step_14736 g).aemeasurable
  rw [← measure_sdiff_null h_step_27802] at hpos
  obtain ⟨w, ⟨h_step_37703, hw⟩, hw0⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨w, h_step_37703, fun g hg ↦ hw0 ⟨g, hg⟩, ?_⟩
  rw [setLAverage_eq, h_step_44010] at hw
  set I := ∫⁻ ζ in D, ∑ g, U g ζ
  have h_step_52482 : (0 : ℝ) < M := by exact_mod_cast hM
  have h_step_39642 : 2 * ENNReal.ofReal (A * h_step_18032) ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hI : I ≠ ⊤ := by
    refine ne_top_of_le_ne_top h_step_39642 (le_trans ?_ key)
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast hM)
  have h_step_55579 : (M : ℝ) * I.toReal ≤ 2 * (A * h_step_18032) := by
    have := ENNReal.toReal_mono h_step_39642 key
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
      (mul_nonneg hA h_step_8067), ENNReal.toReal_ofNat] at this
  have hwr : (∑ g, U g w).toReal ≤ I.toReal / aux_sym_5726 := by
    have := ENNReal.toReal_mono (ENNReal.div_ne_top hI (ENNReal.ofReal_pos.2 h_step_23407).ne') hw
    rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal h_step_23407.le] at this
  have hsum : ∑ g, (S - Real.log (aux_sym_6391 k (F g) w)) ≤ (∑ g, U g w).toReal := by
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_le_sum fun g _ ↦ (le_max_left _ _).trans_eq ENNReal.toReal_ofReal'.symm
  refine hsum.trans (hwr.trans ?_)
  rw [div_le_div_iff₀ h_step_23407 (mul_pos h_step_52482 h_step_23407)]
  nlinarith [mul_le_mul_of_nonneg_right h_step_55579 h_step_23407.le]

end UpperHalfPlane

