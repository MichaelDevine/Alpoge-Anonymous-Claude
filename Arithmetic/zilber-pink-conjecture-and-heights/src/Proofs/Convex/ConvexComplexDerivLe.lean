import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs4138

open Complex Metric Filter Topology

theorem norm_le_of_complex_dist_lem_3 (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖aux_sym_1422.aux_sym_905 l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have h_step_33735 : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ h_step_33735] at h
  have e1 : ‖aux_sym_1422.aux_sym_905 l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [aux_sym_1422.aux_sym_905, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem norm_finset_le_of_complex_lem (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, aux_sym_1422.aux_sym_905 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have aux_sym_8993 : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn aux_sym_8993
  have hs' : HasSum (fun j : ℕ => aux_sym_1422.aux_sym_905 j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => aux_sym_1422.aux_sym_905 j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [aux_sym_1422.aux_sym_905, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize h_step_2211 : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := h_step_2211 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖aux_sym_1422.aux_sym_905 (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := norm_le_of_complex_dist_lem_3 f ζ ρ M hρ hf hM (j + n)
    have h_step_2065 : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ h_step_2065.ne']
    rw [norm_mul, norm_pow, h_step_2211, e2]
    calc ‖aux_sym_1422.aux_sym_905 (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖aux_sym_1422.aux_sym_905 (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg aux_sym_7333 (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem norm_finset_le_of_complex_lem_6 (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (aux_sym_812 : aux_sym_1422.A.aux_sym_2685 μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), aux_sym_1422.aux_sym_905 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖aux_sym_1422.aux_sym_905 l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, h_step_32383, -, hbound⟩ := aux_sym_812
  refine ⟨l, h_step_32383, ?_⟩
  have h_step_37781 : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := norm_finset_le_of_complex_lem f ζ ρ (κ * ‖aux_sym_1422.aux_sym_905 l f ζ‖ * ρ ^ l) hρ h_step_37781 hbound (μ + 1) t ht
  refine h.trans ?_
  generalize h_step_2211 : ‖t - ζ‖ = s at ht ⊢
  have h_step_37854 := norm_nonneg (aux_sym_1422.aux_sym_905 l f ζ)
  generalize ‖aux_sym_1422.aux_sym_905 l f ζ‖ = A at h_step_37854 ⊢
  have hs0 : 0 ≤ s := h_step_2211 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have h_step_18868 : 0 ≤ κ := by linarith
  have aux_sym_5406 : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_step_18868 h_step_37854) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left aux_sym_5406 hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem aux_lem_25555 : IsOpen aux_sym_1422.AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem aux_lem_17023 : IsPreconnected aux_sym_1422.AuxNs14 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem eq_zero_of_complex_deriv_lem_15 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f aux_sym_1422.AuxNs14) (p : ℂ)
    (hp : p ∈ aux_sym_1422.AuxNs14) (hfp : f p ≠ 0) : {u | u ∈ aux_sym_1422.AuxNs14 ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f aux_sym_1422.AuxNs14 := hf.analyticOnNhd aux_lem_25555
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero aux_lem_17023 hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_step_1294
  by_contra aux_sym_8036
  exact hz aux_sym_8036 h_step_1294.2

end aux_sym_1422.A.AuxNs4138

namespace aux_sym_1422.A

theorem aux_lem_941 : aux_sym_1422.A.complexDistNormDef_10 := fun f ζ ρ M hρ hf hM l =>
  AuxNs4138.norm_le_of_complex_dist_lem_3 f ζ ρ M hρ hf hM l

theorem aux_lem_18175 : aux_sym_1422.A.complexDistNormDef_6 := fun f ζ ρ M hρ hf hM n t ht =>
  AuxNs4138.norm_finset_le_of_complex_lem f ζ ρ M hρ hf hM n t ht

theorem aux_lem_25261 : aux_sym_1422.A.complexNormFinsetDef_3 := fun μ κ ρ f ζ hρ aux_sym_812 t ht =>
  AuxNs4138.norm_finset_le_of_complex_lem_6 μ κ ρ f ζ hρ aux_sym_812 t ht

theorem aux_lem_8949 : aux_sym_1422.A.complexDerivDef_20 := fun f hf ⟨p, hp, hfp⟩ =>
  AuxNs4138.eq_zero_of_complex_deriv_lem_15 f hf p hp hfp

end aux_sym_1422.A
