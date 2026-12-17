module

public import Proofs.Convex.ConvexMeasureComplexNeZero

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem integrable_lt_of_complex_analytic_lem
    (hh : AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re})
    (hR : AnalyticAt ℂ R 1)
    (hR' : ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w)
    (hsum : ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
      -deriv riemannZeta w / riemannZeta w - h w)
    {δ : ℝ} (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1 / 2) (aux_sym_8713 : AuxNs4325 δ) :
    ∃ c C' : ℝ, ∀ σ : ℝ, -δ < σ → IntegrableOn
      (fun t : ℝ => (auxDef_9133 t - 4 * c + C' * rexp (-δ * t)) * rexp (-σ * t)) (Ioi 0) := by
  obtain ⟨L, hL⟩ := nnreal_exists_lem_8
  have h_step_54585 := complex_eq_of_analytic_deriv_lem hh hR hR' hsum
  have hlim := tendsto_nhds_of_complex_lem_21 hh hR hR' hsum
  have h_step_37854 : AnalyticAt ℂ (complexDef_133 h R) 0 :=
    complex_analytic_of_deriv_lem_8 hh hR hR' (by simp)
  set A := complexDef_133 h R with hA
  set c := (A 0).re with hc
  obtain ⟨aux_sym_2153, h_step_8232⟩ := nnreal_exists_lem_9 (a := ![12, -24, 12]) aux_lt_lem_168 hL
  have h_step_38552 : LipschitzOnWith aux_sym_2153 auxDef_9133 (Ici 0) := h_step_8232
  have h_step_49321 : Tendsto auxDef_9133 atTop (𝓝 (4 * c)) := by
    have h1 := tendsto_nhds_of_nnreal_lem_7 (a := ![12, -24, 12]) aux_lt_lem_168 hL hlim
    have h2 : c * ∑ k, (![12, -24, 12] : Fin 3 → ℝ) k / (![1, 2, 3] : Fin 3 → ℝ) k = 4 * c := by
      simp [Fin.sum_univ_three]
      ring
    rw [h2] at h1
    exact h1
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_51 (by linarith) aux_sym_8713
  obtain ⟨C', hC'⟩ := eventually_filter_le_of_tendsto_lem hδ (Real.log_pos one_lt_two) h_step_49321 hC
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hC'
  set f : ℝ → ℝ := fun t => auxDef_9133 t - 4 * c + C' * rexp (-δ * t) with hf
  set aux_sym_5554 : ℂ → ℂ := fun s => ∫ t in Ioi (0 : ℝ), (integralExpDef_2 t : ℂ) * Complex.exp (-s * t)
    with h_step_39816
  set P : ℂ → ℂ := fun s => 12 * aux_sym_5554 1 / (1 - s) - 24 * aux_sym_5554 2 / (2 - s) + 12 * aux_sym_5554 3 / (3 - s)
    with hP
  set q : ℂ → ℂ := fun s => 4 * (s ^ 2 - 6 * s + 11) / ((1 - s) * (2 - s) * (3 - s)) with hq
  set F : ℂ → ℂ := fun s => (12 / (1 - s) - 24 / (2 - s) + 12 / (3 - s)) * dslope A 0 s +
    c * q s - P s + C' / (s + δ) with hF
  have h_step_55675 : ∀ s : ℂ, (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) = fun t : ℝ =>
      ((auxDef_9133 t : ℂ) * Complex.exp (-s * t) - (4 * (c : ℂ)) * Complex.exp (-s * t)) +
        (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)) := by
    intro s
    funext t
    simp only [hf]
    push_cast
    ring
  have h_step_21121 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (auxDef_9133 t : ℂ) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => (C' : ℂ) * ((rexp (-δ * t) : ℂ) * Complex.exp (-s * t)))
        (Ioi 0) := by
    intro s hs
    have hsδ : 0 < s.re + δ := by linarith
    exact ⟨integrable_complex_of_nnreal_lem_3 h_step_38552 hs,
      (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul _,
      (integrable_complex_lem_10 hsδ).const_mul _⟩
  have h_step_12817 : ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-s * t)) (Ioi 0) := by
    intro s hs
    obtain ⟨hi1, aux_sym_3241, h_step_49003⟩ := h_step_21121 s hs
    rw [h_step_55675]
    exact (hi1.sub aux_sym_3241).add h_step_49003
  have h_step_54441 : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-s * t) = F s := by
    intro s hs hs1
    obtain ⟨hi1, aux_sym_3241, h_step_49003⟩ := h_step_21121 s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    have hsδ : 0 < s.re + δ := by linarith
    have h_step_54754 : s + δ ≠ 0 := ne_zero_of_complex_lem_97 (by linarith)
    obtain ⟨h1, h2, h3⟩ := ne_zero_of_complex_lem_63 hs1
    have hi12 : IntegrableOn (fun t : ℝ => (auxDef_9133 t : ℂ) * Complex.exp (-s * t) -
        (4 * (c : ℂ)) * Complex.exp (-s * t)) (Ioi 0) := hi1.sub aux_sym_3241
    rw [h_step_55675, integral_add hi12 h_step_49003, integral_sub hi1 aux_sym_3241, integral_const_mul,
      integral_const_mul, integral_complex_of_nnreal_lem_3 hL hs hs1, integral_complex_eq_lem_17 hs,
      integral_complex_eq_lem_4 hsδ, integral_complex_of_deriv_lem (R := R) hsum hs]
    simp only [hF, hP, hq, h_step_39816]
    rw [dslope_of_ne _ hs0, slope_def_module, smul_eq_mul, ← h_step_54585]
    field_simp
    ring
  have hcast : ∀ σ t : ℝ, (f t : ℂ) * Complex.exp (-(σ : ℂ) * t) =
      ((f t * rexp (-σ * t) : ℝ) : ℂ) := by
    intro σ t
    push_cast
    ring_nf
  have h_step_24149 : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0) := by
    intro σ hσ
    have h2 := (h_step_12817 σ (by simpa using hσ)).re
    refine IntegrableOn.congr_fun h2 (fun t _ => ?_) measurableSet_Ioi
    simp only [hcast, RCLike.re_to_complex, Complex.ofReal_re]
  have h_step_5792 : ∀ σ : ℝ, -δ < σ → σ < 1 → AnalyticAt ℂ F σ := by
    intro σ hσ hσ1
    have hσ2 : -1 / 2 < σ := by linarith
    have aux_sym_8919 : (σ : ℂ).re < 1 := by simpa using hσ1
    have h_step_6495 : AnalyticAt ℂ A σ := complex_analytic_of_deriv_lem_11 hh hR hR'
      (by simpa using hσ2) (complex_ne_zero_lem_80 hσ2)
    have aux_sym_8036 : (σ : ℂ) + δ ≠ 0 := ne_zero_of_complex_lem_97 (by simpa using hσ)
    rw [hF]
    exact ((((complex_analytic_lem_30 aux_sym_8919).mul (complex_analytic_lem_28 h_step_37854 h_step_6495)).add
      (analyticAt_const.mul (complex_analytic_lem_57 aux_sym_8919))).sub
      (complex_analytic_lem_112 aux_sym_8919)).add
      (analyticAt_const.div (analyticAt_id.add analyticAt_const) aux_sym_8036)
  have hpos : ∀ t ≥ t₀, 0 ≤ f t := by
    intro t ht
    have h3 := ht₀ t ht
    simp only [hf]
    linarith
  have h_step_29984 := integrable_lt_of_integral_complex_lem (f := f) (F := F) (σ₁ := 0) (σ₂ := 1)
    zero_lt_one hpos h_step_24149 h_step_5792
    (fun σ hσ hσ1 => (h_step_54441 σ (by simpa using hσ) (by simpa using hσ1)).symm)
  exact ⟨c, C', h_step_29984⟩

theorem integrable_lt_lem_3 {δ : ℝ} (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1 / 2)
    (h : AuxNs4325 δ) :
    ∃ ℓ : ℝ, ∀ σ < δ,
      IntegrableOn (fun t => |auxDef_9133 t - ℓ| * rexp (σ * t)) (Set.Ioi 0) := by
  obtain ⟨g, hg, hsum⟩ := complex_deriv_lt_lem_10
  obtain ⟨R, hR, hR'⟩ := complex_analytic_ne_lem_2
  obtain ⟨c, C', hint⟩ := integrable_lt_of_complex_analytic_lem hg hR hR' hsum hδ aux_sym_5513 h
  refine ⟨4 * c, fun σ hσ => ?_⟩
  have h1 := hint (-σ) (by linarith)
  have h2 : IntegrableOn (fun t : ℝ => C' * rexp ((σ - δ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C'
  refine IntegrableOn.congr_fun (Integrable.abs (h1.sub h2)) (fun t _ => ?_) measurableSet_Ioi
  have he : rexp ((σ - δ) * t) = rexp (-δ * t) * rexp (σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  have aux_sym_8526 : (auxDef_9133 t - 4 * c + C' * rexp (-δ * t)) * rexp (-(-σ) * t) -
      C' * (rexp (-δ * t) * rexp (σ * t)) = (auxDef_9133 t - 4 * c) * rexp (σ * t) := by
    rw [neg_neg]
    ring
  simp only [Pi.sub_apply]
  rw [he, aux_sym_8526, abs_mul, abs_of_pos (Real.exp_pos _)]

end aux_sym_9833
