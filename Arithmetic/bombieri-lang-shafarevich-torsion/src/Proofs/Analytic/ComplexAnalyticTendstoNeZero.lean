import Mathlib
import Proofs.Polynomial.PolyMatrixRingHom5
import Proofs.Analytic.ComplexAnalyticDeriv4
import Proofs.Matrix.MatrixComplexAnalytic5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P

open Filter Topology

noncomputable section

namespace AuxNs4916

theorem ne_zero_of_complex_lem_95 (u : ℂ) : aux_sym_2758 u ≠ 0 := Complex.exp_ne_zero _

theorem aux_eq_lem_4171 (a b : ℂ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  unfold aux_sym_2758
  rw [mul_add, Complex.exp_add]

theorem complex_eq_lem_622 (n : ℕ) (u : ℂ) : aux_sym_2758 ((n : ℂ) * u) = aux_sym_2758 u ^ n := by
  unfold aux_sym_2758
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem complex_le_of_eventually_nhds_lem {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ aux_sym_3415 : ℝ, ∀ u : ℂ, aux_sym_3415 ≤ u.im → P (aux_sym_2758 u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, norm_eq_lem_101]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem complex_le_of_eventually_nhds_lem_2 {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ aux_sym_3415 : ℝ, ∀ u : ℂ, aux_sym_3415 ≤ u.im → P (aux_sym_2758 u) := by
  obtain ⟨aux_sym_3415, hY⟩ := complex_le_of_eventually_nhds_lem (eventually_nhdsWithin_iff.mp hP)
  exact ⟨aux_sym_3415, fun u hu => hY u hu (ne_zero_of_complex_lem_95 u)⟩

theorem complex_tendsto_ne_lem_5 (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (complex_tendsto_lem_3 N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem aux_sym_2137 (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (h_step_8747 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, aux_sym_1520, h_step_12111, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_step_8747
  have h_step_6804 : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := aux_sym_1520.continuousAt.eventually_ne h_step_12111
  by_cases h_step_48051 : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h_step_48051] with s hs
    rw [hs, zero_div]
  obtain ⟨p, aux_sym_692, hua, h_step_29172, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_step_48051
  have h_step_6109 : ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_692 s ≠ 0 := hua.continuousAt.eventually_ne h_step_29172
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * aux_sym_692 s / ub s, ((analyticAt_id.pow d).mul hua).div aux_sym_1520 h_step_12111, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_step_6804,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have h_step_6129 : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / aux_sym_692 s, ((analyticAt_id.pow (d + 1)).mul aux_sym_1520).div hua
      h_step_29172, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds h_step_6804,
      nhdsWithin_le_nhds h_step_6109, self_mem_nhdsWithin] with s h1 h2 h3 h_step_54981 h4
    have h_step_6129 : s ≠ 0 := h4
    refine ⟨by simp [h_step_6129, h3, h_step_54981], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem of_complex_lem_189 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ aux_sym_5027 : ℂ → ℂ, AnalyticAt ℂ aux_sym_5027 0 ∧ ∀ᶠ s in 𝓝 0, aux_sym_2758 (aux_sym_5027 s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold aux_sym_2758
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem aux_sym_1414 : IsOpen AuxNs14 := isOpen_lt continuous_const Complex.continuous_im

theorem aux_sym_3350 : IsPreconnected AuxNs14 := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = AuxNs14 := by
    ext w
    simp [AuxNs14]
  rwa [e] at h

theorem complex_eq_lem_188 (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem complex_le_of_analytic_eventually_lem (hJ1 : aux_sym_6704) (hJ2 : aux_sym_2033) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : AuxStruct4), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ aux_sym_3415 : ℝ,
      ∀ u : ℂ, aux_sym_3415 ≤ u.im → L (aux_sym_2758 u ^ ((e * m : ℕ+) : ℕ)) = aux_sym_5590 ((e' : ℂ) * u + aux_sym_262 φ (aux_sym_2758 u)) := by
  obtain ⟨h_step_23458, h_step_31128⟩ := hJ2 (y 0)
  set z0 : ℂ := (h_step_23458 : ℂ) with h_step_53360
  have h_step_18726 : z0 ∈ AuxNs14 := by
    show 0 < (h_step_23458 : ℂ).im
    simpa using h_step_23458.im_pos
  have hAn : AnalyticOnNhd ℂ aux_sym_5590 AuxNs14 := hJ1.1.1.analyticOnNhd aux_sym_1414
  have h_step_32219 : aux_sym_5590 z0 = y 0 := by rw [h_step_53360, complex_eq_lem_22, h_step_31128]
  have hH : AnalyticAt ℂ (fun t => aux_sym_5590 (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 h_step_18726).comp_of_eq h1 (by simp)).sub analyticAt_const
  have h_step_8519 : aux_sym_5590 (z0 + 0) - y 0 = 0 := by rw [add_zero, h_step_32219, sub_self]
  have aux_sym_8036 : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), aux_sym_5590 (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have aux_sym_398 : aux_sym_5590 =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have h_step_12015 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const aux_sym_3350
      h_step_18726 aux_sym_398
    obtain ⟨aux_sym_3415, C, hY⟩ := hJ1.2.2.2.2.2
    set aux_sym_5721 : ℝ := max (max aux_sym_3415 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : aux_sym_3415 ≤ aux_sym_5721 := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ aux_sym_5721 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ aux_sym_5721 := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((aux_sym_5721 : ℂ) * Complex.I) ∈ AuxNs14 := by
      show 0 < ((aux_sym_5721 : ℂ) * Complex.I).im
      rw [complex_eq_lem_188]
      linarith
    have hb := (hY ((aux_sym_5721 : ℂ) * Complex.I) (by rw [complex_eq_lem_188]; exact h1)).2
    rw [h_step_12015 hmem, complex_eq_lem_188] at hb
    linarith
  obtain ⟨m0, ψ, hψ, h_step_43690, hcomp⟩ := complex_analytic_eq_zero_lem_2 (fun t => aux_sym_5590 (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) h_step_8519 (sub_self _) aux_sym_8036
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (complex_analytic_lem_137 ψ hψ m (PNat.ne_zero m))
  refine ⟨0, complexAnalyticDef_4 _ hφ, Or.inr ?_, ?_⟩
  · rw [eq_of_complex_analytic_lem_6]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), h_step_43690, add_zero]
    exact h_step_18726
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = aux_sym_5590 (aux_sym_262 (complexAnalyticDef_4 _ hφ) s) := by
    filter_upwards [(complex_tendsto_ne_lem_5 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (nhds_of_complex_analytic_lem_3 _ hφ),
      nhdsWithin_le_nhds ((complex_tendsto_lem_3 (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨aux_sym_3415, h_step_33655⟩ := complex_le_of_eventually_nhds_lem_2 hP
  refine ⟨aux_sym_3415, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact h_step_33655 u hu

theorem complex_le_of_analytic_eventually_lem_2 (hJ1 : aux_sym_6704) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : AuxStruct4), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ aux_sym_3415 : ℝ,
      ∀ u : ℂ, aux_sym_3415 ≤ u.im → L (aux_sym_2758 u ^ ((e * m : ℕ+) : ℕ)) = aux_sym_5590 ((e' : ℂ) * u + aux_sym_262 φ (aux_sym_2758 u)) := by
  have h_step_31609 : AnalyticAt ℂ aux_sym_10283 0 := hJ1.2.2.2.1
  have hI0 : aux_sym_10283 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨aux_sym_3415, C, hY⟩ := hJ1.2.2.2.2.2
  have aux_sym_8036 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), aux_sym_10283 z = 0 := by
    intro hz
    obtain ⟨aux_sym_6754, h_step_40752⟩ := complex_le_of_eventually_nhds_lem hz
    have h1 : aux_sym_3415 ≤ ((max aux_sym_3415 aux_sym_6754 : ℝ) * Complex.I : ℂ).im := by
      rw [complex_eq_lem_188]; exact le_max_left _ _
    have h2 : aux_sym_6754 ≤ ((max aux_sym_3415 aux_sym_6754 : ℝ) * Complex.I : ℂ).im := by
      rw [complex_eq_lem_188]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [h_step_40752 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, h_step_43690, hcomp⟩ := complex_analytic_eq_zero_lem_2 aux_sym_10283 y h_step_31609 hy hI0 hy0 aux_sym_8036
  have h_step_28238 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (complex_tendsto_ne_lem_5 _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, h_step_39040⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h_step_28238
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := h_step_39040.self_of_nhds
    rw [h_step_43690, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨aux_sym_5027, h_step_1004, hee⟩ := of_complex_lem_189 w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => aux_sym_5027 (s ^ (m : ℕ))) 0 := complex_analytic_lem_137 aux_sym_5027 h_step_1004 m hm
  refine ⟨k * m, complexAnalyticDef_4 _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖aux_sym_5027 0‖ + 1 with hB
  have aux_sym_7917 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖aux_sym_5027 t‖ < B :=
    h_step_1004.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := complex_tendsto_lem_3 (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      aux_sym_262 (complexAnalyticDef_4 _ hφ) s = aux_sym_5027 (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      aux_sym_2758 (aux_sym_5027 (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      aux_sym_10283 (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖aux_sym_5027 (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (nhds_of_complex_analytic_lem_3 _ hφ), nhdsWithin_le_nhds (hTm.eventually h_step_39040),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (complex_tendsto_ne_lem_5 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually aux_sym_7917)] with s h1 h2 h3 h4 h5 aux_sym_10106
    exact ⟨h1, h2, h3, h4, h5.2, aux_sym_10106⟩
  obtain ⟨aux_sym_6754, h_step_40752⟩ := complex_le_of_eventually_nhds_lem_2 hP
  refine ⟨max (max aux_sym_6754 0) (aux_sym_3415 + B), fun u hu => ?_⟩
  have hu1 : aux_sym_6754 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : aux_sym_3415 + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := h_step_40752 u hu1
  set q := aux_sym_2758 u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + aux_sym_262 (complexAnalyticDef_4 _ hφ) q with hz
  have h_step_15183 : aux_sym_2758 z = ψ (q ^ (m : ℕ)) := by
    rw [hz, aux_eq_lem_4171, complex_eq_lem_622, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have h_step_54447 : aux_sym_3415 ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (aux_sym_5027 (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have aux_sym_7858 : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have aux_sym_755 : -‖aux_sym_5027 (q ^ (m : ℕ))‖ ≤ (aux_sym_5027 (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z h_step_54447).1
  rw [h_step_15183, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem aux_lem_17524 (hJ1 : aux_sym_6704) (hJ2 : aux_sym_2033) : complexDef_225 := by
  intro a b hb
  obtain ⟨a', ha', aux_sym_8343, -⟩ := aux_lem_93 a
  obtain ⟨b', hb', hfb, -⟩ := aux_lem_93 b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), aux_sym_262 a s / aux_sym_262 b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds aux_sym_8343, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases aux_sym_2137 a' b' ha' hb' (aux_sym_8807 b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine complex_le_of_analytic_eventually_lem hJ1 hJ2 (fun s => aux_sym_262 a s / aux_sym_262 b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine complex_le_of_analytic_eventually_lem_2 hJ1 (fun s => aux_sym_262 a s / aux_sym_262 b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end AuxNs4916

theorem aux_lem_13134 (hJ1 : aux_sym_6704) (hJ2 : aux_sym_2033) : complexDef_225 := AuxNs4916.aux_lem_17524 hJ1 hJ2

theorem aux_lem_3803 (hJ1 : aux_sym_6704) (hJ2 : aux_sym_2033) : aux_sym_7320 := ⟨aux_lem_12662, aux_lem_13134 hJ1 hJ2⟩

theorem aux_lem_25933 : complexDef_225 := aux_lem_13134 aux_sym_1422.J.aux_lem_6848 aux_sym_1422.J.aux_lem_4689

theorem aux_lem_16903 : aux_sym_7320 := aux_lem_3803 aux_sym_1422.J.aux_lem_6848 aux_sym_1422.J.aux_lem_4689

end

end aux_sym_1422.P
