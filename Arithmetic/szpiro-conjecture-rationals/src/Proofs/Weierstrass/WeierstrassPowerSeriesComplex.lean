module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019

open Filter Topology PowerSeries

section Taylor

private def AuxNs5597 (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma AuxNs5597.complex_coeff_of_power_series_lem {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma AuxNs5597.aux_lem_42 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) : AnalyticAt ℂ f 0 :=
  h.complex_coeff_of_power_series_lem.analyticAt

private lemma AuxNs5597.aux_lem_392 {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : AuxNs5597 f s) (h' : AuxNs5597 f s') :
    s = s' := by
  have e := h.complex_coeff_of_power_series_lem.eq_formalMultilinearSeries h'.complex_coeff_of_power_series_lem
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma AuxNs5597.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) (e : f =ᶠ[𝓝 0] g) :
    AuxNs5597 g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma AuxNs5597.norm_of_complex_lem_6 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.complex_coeff_of_power_series_lem
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma of_complex_lem_493 (c : ℂ) : AuxNs5597 (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma AuxNs5597.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : AuxNs5597 f s) (hg : AuxNs5597 g t) :
    AuxNs5597 (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma AuxNs5597.aux_sym_60 {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : AuxNs5597 f s) (hg : AuxNs5597 g t) :
    AuxNs5597 (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma AuxNs5597.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : AuxNs5597 f s) (hg : AuxNs5597 g t) :
    AuxNs5597 (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.norm_of_complex_lem_6, hg.norm_of_complex_lem_6] with q h1 h2 n1 aux_sym_6544
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl aux_sym_8910 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at aux_sym_8910
    rw [← aux_sym_8910, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 aux_sym_6544]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 aux_sym_6544).of_norm.hasSum

private lemma AuxNs5597.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) (n : ℕ) :
    AuxNs5597 (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using of_complex_lem_493 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def powerSeriesComplexDerivDef (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma of_complex_analytic_lem_16 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AuxNs5597 f (powerSeriesComplexDerivDef f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [powerSeriesComplexDerivDef, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma eq_of_complex_lem_1078 (f : ℂ → ℂ) : constantCoeff (powerSeriesComplexDerivDef f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSeriesComplexDerivDef]

private lemma AuxNs5597.aux_lem_224 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : AuxNs5597 f s) :
    AuxNs5597 (deriv f) (PowerSeries.derivative s) := by
  have hf := h.aux_lem_42
  have hs : s = powerSeriesComplexDerivDef f := h.aux_lem_392 (of_complex_analytic_lem_16 hf)
  suffices e : PowerSeries.derivative s = powerSeriesComplexDerivDef (deriv f) by
    rw [e]; exact of_complex_analytic_lem_16 hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [powerSeriesComplexDerivDef, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section AuxNs5668

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def aux_sym_10431 (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def aux_sym_2797 (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * aux_sym_10431 W L z - W.a₃) / 2

private noncomputable def auxDef_14106 (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def weierstrassDef_18 (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * auxDef_14106 W L z - W.a₃ * z ^ 3) / 2

private noncomputable def complexDef_600 (z : ℂ) : ℂ := -(z * auxDef_14106 W L z) / weierstrassDef_18 W L z

private noncomputable def complexDef_405 (z : ℂ) : ℂ := -z ^ 3 / weierstrassDef_18 W L z

private lemma weierstrass_eq_of_complex_lem_20 (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma weierstrass_eq_of_complex_lem_3 (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma aux_eq_lem_2695 {z : ℂ} (hz : z ≠ 0) : auxDef_14106 W L z = z ^ 2 * aux_sym_10431 W L z := by
  rw [auxDef_14106, weierstrass_eq_of_complex_lem_20, aux_sym_10431]
  field_simp
  ring

private lemma eq_of_complex_lem_338 {z : ℂ} (hz : z ≠ 0) : weierstrassDef_18 W L z = z ^ 3 * aux_sym_2797 W L z := by
  rw [weierstrassDef_18, aux_eq_lem_2695 W L hz, weierstrass_eq_of_complex_lem_3, aux_sym_2797]
  field_simp
  ring

private lemma aux_eq_lem_9032 : auxDef_14106 W L 0 = 1 := by simp [auxDef_14106]

private lemma aux_eq_lem_10989 : weierstrassDef_18 W L 0 = -1 := by
  simp [weierstrassDef_18, aux_eq_lem_9032]

private lemma complex_analytic_lem_140 : AnalyticAt ℂ (auxDef_14106 W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold auxDef_14106
  fun_prop

private lemma complex_analytic_lem_91 : AnalyticAt ℂ (weierstrassDef_18 W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := complex_analytic_lem_140 W L
  unfold weierstrassDef_18
  fun_prop

private lemma complex_analytic_lem_131 : AnalyticAt ℂ (complexDef_600 W L) 0 :=
  (analyticAt_id.mul (complex_analytic_lem_140 W L)).neg.div (complex_analytic_lem_91 W L)
    (by rw [aux_eq_lem_10989]; norm_num)

private lemma complex_analytic_lem_69 : AnalyticAt ℂ (complexDef_405 W L) 0 :=
  (analyticAt_id.pow 3).neg.div (complex_analytic_lem_91 W L) (by rw [aux_eq_lem_10989]; norm_num)

private lemma aux_eq_zero_lem_527 : complexDef_600 W L 0 = 0 := by simp [complexDef_600]

private lemma aux_eq_zero_lem_1317 : complexDef_405 W L 0 = 0 := by simp [complexDef_405]

private lemma eq_of_complex_lem_450 {z : ℂ} (hz : z ≠ 0) : complexDef_600 W L z = -aux_sym_10431 W L z / aux_sym_2797 W L z := by
  rw [complexDef_600, aux_eq_lem_2695 W L hz, eq_of_complex_lem_338 W L hz]
  calc -(z * (z ^ 2 * aux_sym_10431 W L z)) / (z ^ 3 * aux_sym_2797 W L z)
      = z ^ 3 * -aux_sym_10431 W L z / (z ^ 3 * aux_sym_2797 W L z) := by ring
    _ = -aux_sym_10431 W L z / aux_sym_2797 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma eq_of_complex_lem_782 {z : ℂ} (hz : z ≠ 0) : complexDef_405 W L z = -1 / aux_sym_2797 W L z := by
  rw [complexDef_405, eq_of_complex_lem_338 W L hz]
  calc -z ^ 3 / (z ^ 3 * aux_sym_2797 W L z) = z ^ 3 * -1 / (z ^ 3 * aux_sym_2797 W L z) := by ring
    _ = -1 / aux_sym_2797 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma of_complex_lem_720 (hW : weierstrassComplexDef_10 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    aux_sym_2797 W L z ^ 2 + W.a₁ * aux_sym_10431 W L z * aux_sym_2797 W L z + W.a₃ * aux_sym_2797 W L z =
      aux_sym_10431 W L z ^ 3 + W.a₂ * aux_sym_10431 W L z ^ 2 + W.a₄ * aux_sym_10431 W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [aux_sym_2797, aux_sym_10431, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end AuxNs5668

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma weierstrass_deriv_of_complex_lem {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma deriv_of_complex_lem_6 {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma deriv_eq_of_complex_lem_12 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have aux_sym_6647 : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := weierstrass_deriv_of_complex_lem L hz
  have h1 := ((deriv_of_complex_lem_6 L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq aux_sym_6647
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma of_complex_lem_383 (X Y D Q : ℂ) (hY : Y ≠ 0) (h_step_12743 : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * h_step_12743
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma eq_of_complex_lem_787 (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma eventually_lem_15 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrassDef_18 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((complex_analytic_lem_91 W L).continuousAt.eventually_ne (by rw [aux_eq_lem_10989]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma ne_zero_of_weierstrass_complex_lem {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    weierstrassDef_18 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ aux_sym_2797 W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [eq_of_complex_lem_338 W L hz, h, mul_zero]
  · rw [weierstrass_eq_of_complex_lem_3, h]
    field_simp
    ring

private lemma eventually_lem_18 (hW : weierstrassComplexDef_10 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    complexDef_405 W L z = complexDef_600 W L z ^ 3 + W.a₁ * complexDef_600 W L z * complexDef_405 W L z +
      W.a₂ * complexDef_600 W L z ^ 2 * complexDef_405 W L z + W.a₃ * complexDef_405 W L z ^ 2 +
      W.a₄ * complexDef_600 W L z * complexDef_405 W L z ^ 2 + W.a₆ * complexDef_405 W L z ^ 3 := by
  filter_upwards [eventually_lem_15 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [aux_eq_zero_lem_527, aux_eq_zero_lem_1317]
  obtain ⟨h_step_45742, hy, -⟩ := ne_zero_of_weierstrass_complex_lem W L hz hg
  rw [eq_of_complex_lem_450 W L hz, eq_of_complex_lem_782 W L hz]
  exact eq_of_complex_lem_787 W _ _ hy (of_complex_lem_720 W L hW h_step_45742)

private lemma deriv_lem_5 : HasDerivAt (complexDef_600 W L) 1 0 := by
  have hX := (complex_analytic_lem_140 W L).differentiableAt.hasDerivAt
  have hY := (complex_analytic_lem_91 W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [aux_eq_lem_10989]; norm_num)
  have e : complexDef_600 W L = fun z => -(z * auxDef_14106 W L z) / weierstrassDef_18 W L z := rfl
  rw [e]
  convert h using 1
  simp [aux_eq_lem_9032, aux_eq_lem_10989]

private lemma complex_deriv_lem_146 (hW : weierstrassComplexDef_10 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (complexDef_600 W L) (1 - W.a₁ * complexDef_600 W L z - W.a₂ * complexDef_600 W L z ^ 2 -
      2 * W.a₃ * complexDef_405 W L z - 2 * W.a₄ * complexDef_600 W L z * complexDef_405 W L z -
      3 * W.a₆ * complexDef_405 W L z ^ 2) z := by
  filter_upwards [eventually_lem_15 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [aux_eq_zero_lem_527, aux_eq_zero_lem_1317] using deriv_lem_5 W L
  obtain ⟨h_step_45742, hy, hD⟩ := ne_zero_of_weierstrass_complex_lem W L hz hg
  have hP := weierstrass_deriv_of_complex_lem L h_step_45742
  have hX : HasDerivAt (aux_sym_10431 W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (aux_sym_2797 W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((deriv_of_complex_lem_6 L h_step_45742).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -aux_sym_10431 W L u / aux_sym_2797 W L u) =ᶠ[𝓝 z] complexDef_600 W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h_step_45742] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [eq_of_complex_lem_450 W L hu0]
  rw [eq_of_complex_lem_450 W L hz, eq_of_complex_lem_782 W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine of_complex_lem_383 W _ _ _ _ hy rfl ?_ (of_complex_lem_720 W L hW h_step_45742)
  rw [deriv_eq_of_complex_lem_12 L h_step_45742 hD, hW.1, aux_sym_10431]
  ring

private lemma complex_eventually_eq_lem_5 : ∀ᶠ z in 𝓝 (0 : ℂ), complexDef_405 W L z = weierstrassComplexDef_5 W L z := by
  filter_upwards [eventually_lem_15 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [aux_eq_zero_lem_1317, weierstrassComplexDef_5, L.lattice.zero_mem]
  obtain ⟨h_step_45742, -, -⟩ := ne_zero_of_weierstrass_complex_lem W L hz hg
  simp only [weierstrassComplexDef_5, h_step_45742, ↓reduceIte]
  rw [eq_of_complex_lem_782 W L hz, aux_sym_2797, aux_sym_10431, div_div_eq_mul_div]
  ring

end Derivative

theorem aux_lem_12626 : weierstrassPowerSeriesComplexDef := by
  intro W L hW φ g h_step_1004 hg
  have sg : AuxNs5597 g φ := hg
  have h_step_12938 : AnalyticAt ℂ g 0 := sg.aux_lem_42
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using h_step_1004
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using h_step_12938.continuousAt.tendsto
  set t := complexDef_600 W L ∘ g
  set w := complexDef_405 W L ∘ g
  have h_step_22861 : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (complexDef_600 W L) (g 0) by rw [hg0]; exact complex_analytic_lem_131 W L).comp h_step_12938
  have h_step_38861 : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (complexDef_405 W L) (g 0) by rw [hg0]; exact complex_analytic_lem_69 W L).comp h_step_12938
  have st := of_complex_analytic_lem_16 h_step_22861
  have aux_sym_2220 := of_complex_analytic_lem_16 h_step_38861
  set aux_sym_7758 := powerSeriesComplexDerivDef t
  set ws := powerSeriesComplexDerivDef w
  refine ⟨(aux_sym_7758, ws), ?_, ?_, ?_⟩
  · unfold weierstrassPowerSeriesDef_6
    refine ⟨?_, ?_, ?_⟩
    · simp [aux_sym_7758, eq_of_complex_lem_1078, t, hg0, aux_eq_zero_lem_527]
    · simp [ws, eq_of_complex_lem_1078, w, hg0, aux_eq_zero_lem_1317]
    · have aux_sym_8803 := (((((st.pow 3).add (((of_complex_lem_493 W.a₁).mul st).mul aux_sym_2220)).add
        (((of_complex_lem_493 W.a₂).mul (st.pow 2)).mul aux_sym_2220)).add ((of_complex_lem_493 W.a₃).mul (aux_sym_2220.pow 2))).add
        (((of_complex_lem_493 W.a₄).mul st).mul (aux_sym_2220.pow 2))).add ((of_complex_lem_493 W.a₆).mul (aux_sym_2220.pow 3))
      refine aux_sym_2220.aux_lem_392 (aux_sym_8803.congr ?_)
      filter_upwards [hgt.eventually (eventually_lem_18 W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold weierstrassPowerSeriesDef_4
    refine ⟨h_step_1004, ?_⟩
    have sU := (((((of_complex_lem_493 1).aux_sym_60 ((of_complex_lem_493 W.a₁).mul st)).aux_sym_60
      ((of_complex_lem_493 W.a₂).mul (st.pow 2))).aux_sym_60
      (((of_complex_lem_493 2).mul (of_complex_lem_493 W.a₃)).mul aux_sym_2220)).aux_sym_60
      ((((of_complex_lem_493 2).mul (of_complex_lem_493 W.a₄)).mul st).mul aux_sym_2220)).aux_sym_60
      (((of_complex_lem_493 3).mul (of_complex_lem_493 W.a₆)).mul (aux_sym_2220.pow 2))
    have e := (st.aux_lem_224).aux_lem_392 ((sg.aux_lem_224.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (complex_deriv_lem_146 W L hW),
      h_step_12938.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact aux_sym_2220.congr (hgt.eventually (complex_eventually_eq_lem_5 W L))

end AuxNs3019
