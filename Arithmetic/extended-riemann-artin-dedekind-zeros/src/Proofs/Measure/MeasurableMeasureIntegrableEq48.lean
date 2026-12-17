module

public import Proofs.Measure.MeasureIntegralNumberFieldExists
public import Proofs.Measure.MeasurableMeasureIntegrable123

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

theorem eq_of_complex_continuous_lem_8 {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {s₀ : ℂ}
    (hs₀ : s₀ ∈ U) (hf : ContinuousAt f s₀) (hg : ContinuousAt g s₀)
    (h : ∀ s ∈ U, s ≠ 1 → s ≠ 2 → s ≠ 3 → f s = g s) : f s₀ = g s₀ := by
  have aux_sym_8036 : ∀ k : ℂ, ∀ᶠ s in 𝓝[≠] s₀, s ≠ k := by
    intro k
    by_cases hk : s₀ = k
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with s hs using hs
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hk)
  have aux_sym_398 : f =ᶠ[𝓝[≠] s₀] g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hs₀), aux_sym_8036 1, aux_sym_8036 2,
      aux_sym_8036 3] with s hs h1 h2 h3
    exact h s hs h1 h2 h3
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' aux_sym_398.symm)

theorem complex_deriv_lt_of_integrable_lem {a : ℕ → ℝ} {α δ ℓ : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (hδ : 0 < δ)
    (hint : ∀ σ < δ, IntegrableOn
      (fun t => |auxDef_5374 a α t - ℓ| * rexp (σ * t)) (Ioi 0)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 - δ < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1) := by
  obtain ⟨L, hL⟩ := nnreal_exists_lem_4 ha ha' hα hα'
  set D := integralDef_8 a α with hD
  set S := auxDef_5374 a α with hS
  have h_step_38171 : S = integralSumDef ![12, -24, 12] ![1, 2, 3] D := rfl
  have h_step_22873 : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k <;> norm_num
  obtain ⟨L', hL'⟩ := nnreal_exists_lem_9 (a := ![12, -24, 12]) h_step_22873 hL
  rw [← h_step_38171] at hL'
  have hSc : ContinuousOn S (Ioi 0) := hL'.continuousOn.mono Ioi_subset_Ici_self
  set R : ℂ → ℂ := AuxNs3680.aux_sym_10388 (fun t => ((S t - ℓ : ℝ) : ℂ)) with hR
  have h_step_44974 : ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * t))
        (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Complex.continuous_ofReal.comp_continuousOn (hSc.sub continuousOn_const)).mul
        (by fun_prop)
    refine (hint (-σ) (by linarith)).mono' hmeas (ae_of_all _ fun t => le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    simp
  have h_step_29834 : DifferentiableOn ℂ R {s : ℂ | -δ < s.re} := AuxNs3680.complex_deriv_lt_of_integrable_lem_2 h_step_44974
  set aux_sym_6270 : ℂ → ℂ := fun z => ∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) with h_step_6363
  have h_step_28953 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => (D t : ℂ) * Complex.exp (-(σ : ℂ) * t)) (Ioi 0) := by
    intro σ hσ
    have h1 := AuxNs1989.integrable_complex_of_nnreal_lem_2 (AuxNs1989.of_nnreal_lem_311 hL)
      (z := (σ : ℂ)) (by simpa using hσ)
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : (0 : ℝ) < t := ht
    simp only [max_eq_left ht'.le]
  have h_step_19473 : DifferentiableOn ℂ aux_sym_6270 {s : ℂ | 0 < s.re} := AuxNs3680.complex_deriv_lt_of_integrable_lem_2 h_step_28953
  have h_step_8232 : ∀ s : ℂ, 0 < s.re →
      ∫ t in Ioi (0 : ℝ), (S t : ℂ) * Complex.exp (-s * t) = ℓ / s + R s := by
    intro s hs
    have hR1 : IntegrableOn (fun t : ℝ => ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      AuxNs3680.integrable_complex_lem_15 h_step_44974 (by linarith)
    have hE : IntegrableOn (fun t : ℝ => (ℓ : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0).const_mul _
    have hsplit : ∀ t : ℝ, (S t : ℂ) * Complex.exp (-s * t) =
        ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) + (ℓ : ℂ) * Complex.exp (-s * t) := by
      intro t
      push_cast
      ring
    have hRs : R s = ∫ t in Ioi (0 : ℝ), ((S t - ℓ : ℝ) : ℂ) * Complex.exp (-s * t) := rfl
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    simp_rw [hsplit]
    rw [integral_add hR1 hE, integral_const_mul,
      integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0, ← hRs]
    field_simp
    simp
    ring
  have h_step_7688 : ∀ s : ℂ, 0 < s.re → s ≠ 1 → s ≠ 2 → s ≠ 3 →
      aux_sym_6270 s = ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
        (12 * aux_sym_6270 1 * ((2 - s) * (3 - s)) - 24 * aux_sym_6270 2 * ((1 - s) * (3 - s)) +
          12 * aux_sym_6270 3 * ((1 - s) * (2 - s)))) / 24 := by
    intro s hs h1 h2 h3
    have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
      intro k
      fin_cases k <;> simpa
    have aux_sym_4200 := integral_complex_of_nnreal_lem_2 (a := ![12, -24, 12]) h_step_22873 hL hs hsr
    rw [← h_step_38171, h_step_8232 s hs] at aux_sym_4200
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg] at aux_sym_4200
    have e1 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-1 * t)) = aux_sym_6270 1 := rfl
    have e2 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-2 * t)) = aux_sym_6270 2 := rfl
    have aux_sym_7858 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-3 * t)) = aux_sym_6270 3 := rfl
    have aux_sym_4847 : (∫ t in Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) = aux_sym_6270 s := rfl
    rw [e1, e2, aux_sym_7858, aux_sym_4847] at aux_sym_4200
    have h_step_48525 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h2' : (2 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have h_step_54981 : (3 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
    rw [aux_sym_4200]
    field_simp
    ring
  set G : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ / s + R s) +
    (12 * aux_sym_6270 1 * ((2 - s) * (3 - s)) - 24 * aux_sym_6270 2 * ((1 - s) * (3 - s)) +
      12 * aux_sym_6270 3 * ((1 - s) * (2 - s)))) / 24 with hG
  have aux_sym_3246 : ∀ s : ℂ, 0 < s.re → aux_sym_6270 s = G s := by
    intro s₀ hs₀
    have hs0 : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀
    have h_step_50180 : DifferentiableAt ℂ R s₀ :=
      h_step_29834.differentiableAt ((AuxNs3680.complex_lt_lem_6 (-δ)).mem_nhds (by simp only [mem_ofPred_eq]; linarith))
    have h_step_54831 : DifferentiableAt ℂ aux_sym_6270 s₀ :=
      h_step_19473.differentiableAt ((AuxNs3680.complex_lt_lem_6 0).mem_nhds hs₀)
    refine eq_of_complex_continuous_lem_8 (AuxNs3680.complex_lt_lem_6 0) hs₀ h_step_54831.continuousAt
      ?_ (fun s hs h1 h2 h3 => h_step_7688 s hs h1 h2 h3)
    have hc : ContinuousAt (fun s : ℂ => ℓ / s + R s) s₀ :=
      (continuousAt_const.div continuousAt_id hs0).add h_step_50180.continuousAt
    simp only [hG]
    fun_prop
  set V : ℂ → ℂ := fun s => ((1 - s) * (2 - s) * (3 - s) * (ℓ + s * R s) +
    s * (12 * aux_sym_6270 1 * ((2 - s) * (3 - s)) - 24 * aux_sym_6270 2 * ((1 - s) * (3 - s)) +
      12 * aux_sym_6270 3 * ((1 - s) * (2 - s)))) / 24 with hV
  have h_step_9243 : DifferentiableOn ℂ V {s : ℂ | -δ < s.re} := by
    intro s hs
    have h_step_50180 : DifferentiableAt ℂ R s := h_step_29834.differentiableAt ((AuxNs3680.complex_lt_lem_6 (-δ)).mem_nhds hs)
    simp only [hV]
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have h_step_53471 : ∀ s : ℂ, 0 < s.re → s * aux_sym_6270 s = V s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [aux_sym_3246 s hs]
    simp only [hG, hV]
    field_simp
  refine ⟨fun w => w ^ 2 * V (w - 1) + (w + 1) * α, ?_, ?_⟩
  · intro w hw
    have hw' : w - 1 ∈ {s : ℂ | -δ < s.re} := by
      simp only [mem_ofPred_eq, Complex.sub_re, Complex.one_re] at hw ⊢
      linarith
    have h_step_34148 : DifferentiableAt ℂ V (w - 1) :=
      h_step_9243.differentiableAt ((AuxNs3680.complex_lt_lem_6 (-δ)).mem_nhds hw')
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => V (w - 1)) w :=
      h_step_34148.comp w (differentiableAt_id.sub_const 1)
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  · intro w hw
    have hs : 0 < (w - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hs0 : w - 1 ≠ 0 := by
      intro h0
      rw [h0] at hs
      simp at hs
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hw
    have hE := integral_complex_lem_10 ha ha' (α := α) hs
    rw [sub_add_cancel] at hE
    have h_step_42058 : aux_sym_6270 (w - 1) = 1 / (w - 1) * ((w ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-w) - α / (w - 1)) := hE
    have h2 := h_step_53471 (w - 1) hs
    rw [h_step_42058] at h2
    simp only
    rw [← h2]
    field_simp
    ring

end aux_sym_9833
