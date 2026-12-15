module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

@[expose] public section

namespace Corollaries

open Filter Topology PowerSeries

section Taylor

private def MatrixLinearSumsNs (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma MatrixLinearSumsNs.coeff_eq_lem_4 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma MatrixLinearSumsNs.core_arithmetic_le_lem_4 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) : AnalyticAt ℂ f 0 :=
  h.coeff_eq_lem_4.analyticAt

private lemma MatrixLinearSumsNs.convex_measure_mem_lem_14 {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) (h' : MatrixLinearSumsNs f s') :
    s = s' := by
  have e := h.coeff_eq_lem_4.eq_formalMultilinearSeries h'.coeff_eq_lem_4
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma MatrixLinearSumsNs.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) (e : f =ᶠ[𝓝 0] g) :
    MatrixLinearSumsNs g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma MatrixLinearSumsNs.norm_eq_lem_120 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.coeff_eq_lem_4
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma abelian_heights_eq_lem_1798 (c : ℂ) : MatrixLinearSumsNs (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma MatrixLinearSumsNs.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : MatrixLinearSumsNs f s) (hg : MatrixLinearSumsNs g t) :
    MatrixLinearSumsNs (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma MatrixLinearSumsNs.core_arithmetic_prop_lem_12 {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : MatrixLinearSumsNs f s) (hg : MatrixLinearSumsNs g t) :
    MatrixLinearSumsNs (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma MatrixLinearSumsNs.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : MatrixLinearSumsNs f s) (hg : MatrixLinearSumsNs g t) :
    MatrixLinearSumsNs (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.norm_eq_lem_120, hg.norm_eq_lem_120] with q h1 h2 n1 polynomial_rings_not_lem_24
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl artin_galois_exists_lem_838 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at artin_galois_exists_lem_838
    rw [← artin_galois_exists_lem_838, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 polynomial_rings_not_lem_24]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 polynomial_rings_not_lem_24).of_norm.hasSum

private lemma MatrixLinearSumsNs.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) (n : ℕ) :
    MatrixLinearSumsNs (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using abelian_heights_eq_lem_1798 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def abelianHeightsDef_688 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma abelian_heights_prop_lem_588 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    MatrixLinearSumsNs f (abelianHeightsDef_688 f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [abelianHeightsDef_688, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma deriv_coeff_eq_lem_84 (f : ℂ → ℂ) : constantCoeff (abelianHeightsDef_688 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [abelianHeightsDef_688]

private lemma MatrixLinearSumsNs.mvpoly_poly_deriv_mem_lem {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : MatrixLinearSumsNs f s) :
    MatrixLinearSumsNs (deriv f) (PowerSeries.derivative s) := by
  have hf := h.core_arithmetic_le_lem_4
  have hs : s = abelianHeightsDef_688 f := h.convex_measure_mem_lem_14 (abelian_heights_prop_lem_588 hf)
  suffices e : PowerSeries.derivative s = abelianHeightsDef_688 (deriv f) by
    rw [e]; exact abelian_heights_prop_lem_588 hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [abelianHeightsDef_688, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section SchemesCurvesNs798

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def artinGaloisDef_1550 (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def artinGaloisDef_428 (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * artinGaloisDef_1550 W L z - W.a₃) / 2

private noncomputable def absDef_580 (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def absDef_188 (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * absDef_580 W L z - W.a₃ * z ^ 3) / 2

private noncomputable def abelianHeightsDef_786 (z : ℂ) : ℂ := -(z * absDef_580 W L z) / absDef_188 W L z

private noncomputable def abelianHeightsDef_548 (z : ℂ) : ℂ := -z ^ 3 / absDef_188 W L z

private lemma abelian_heights_eq_lem_1904 (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma deriv_eq_lem_26 (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma abelian_heights_eq_lem_484 {z : ℂ} (hz : z ≠ 0) : absDef_580 W L z = z ^ 2 * artinGaloisDef_1550 W L z := by
  rw [absDef_580, abelian_heights_eq_lem_1904, artinGaloisDef_1550]
  field_simp
  ring

private lemma abelian_heights_eq_lem_1024 {z : ℂ} (hz : z ≠ 0) : absDef_188 W L z = z ^ 3 * artinGaloisDef_428 W L z := by
  rw [absDef_188, abelian_heights_eq_lem_484 W L hz, deriv_eq_lem_26, artinGaloisDef_428]
  field_simp
  ring

private lemma abelian_heights_eq_lem_1758 : absDef_580 W L 0 = 1 := by simp [absDef_580]

private lemma abelian_heights_eq_lem_2128 : absDef_188 W L 0 = -1 := by
  simp [absDef_188, abelian_heights_eq_lem_1758]

private lemma abelian_heights_eq_lem_3024 : AnalyticAt ℂ (absDef_580 W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold absDef_580
  fun_prop

private lemma abelian_heights_eq_lem_1982 : AnalyticAt ℂ (absDef_188 W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := abelian_heights_eq_lem_3024 W L
  unfold absDef_188
  fun_prop

private lemma abelian_heights_eq_lem_2894 : AnalyticAt ℂ (abelianHeightsDef_786 W L) 0 :=
  (analyticAt_id.mul (abelian_heights_eq_lem_3024 W L)).neg.div (abelian_heights_eq_lem_1982 W L)
    (by rw [abelian_heights_eq_lem_2128]; norm_num)

private lemma abelian_heights_eq_zero_lem_124 : AnalyticAt ℂ (abelianHeightsDef_548 W L) 0 :=
  (analyticAt_id.pow 3).neg.div (abelian_heights_eq_lem_1982 W L) (by rw [abelian_heights_eq_lem_2128]; norm_num)

private lemma abelian_heights_eq_zero_lem_66 : abelianHeightsDef_786 W L 0 = 0 := by simp [abelianHeightsDef_786]

private lemma abelian_heights_ne_zero_lem_224 : abelianHeightsDef_548 W L 0 = 0 := by simp [abelianHeightsDef_548]

private lemma abelian_heights_eq_lem_1374 {z : ℂ} (hz : z ≠ 0) : abelianHeightsDef_786 W L z = -artinGaloisDef_1550 W L z / artinGaloisDef_428 W L z := by
  rw [abelianHeightsDef_786, abelian_heights_eq_lem_484 W L hz, abelian_heights_eq_lem_1024 W L hz]
  calc -(z * (z ^ 2 * artinGaloisDef_1550 W L z)) / (z ^ 3 * artinGaloisDef_428 W L z)
      = z ^ 3 * -artinGaloisDef_1550 W L z / (z ^ 3 * artinGaloisDef_428 W L z) := by ring
    _ = -artinGaloisDef_1550 W L z / artinGaloisDef_428 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma abelian_heights_eq_lem_2296 {z : ℂ} (hz : z ≠ 0) : abelianHeightsDef_548 W L z = -1 / artinGaloisDef_428 W L z := by
  rw [abelianHeightsDef_548, abelian_heights_eq_lem_1024 W L hz]
  calc -z ^ 3 / (z ^ 3 * artinGaloisDef_428 W L z) = z ^ 3 * -1 / (z ^ 3 * artinGaloisDef_428 W L z) := by ring
    _ = -1 / artinGaloisDef_428 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma abelian_heights_eq_lem_2476 (hW : IsAbelianHeightsEqPred336 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    artinGaloisDef_428 W L z ^ 2 + W.a₁ * artinGaloisDef_1550 W L z * artinGaloisDef_428 W L z + W.a₃ * artinGaloisDef_428 W L z =
      artinGaloisDef_1550 W L z ^ 3 + W.a₂ * artinGaloisDef_1550 W L z ^ 2 + W.a₄ * artinGaloisDef_1550 W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [artinGaloisDef_428, artinGaloisDef_1550, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end SchemesCurvesNs798

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma has_deriv_deriv_prop_lem {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma has_deriv_deriv_prop_lem_2 {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma deriv_eq_lem_298 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have witt_subspace_eq_zero_lem_174 : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := has_deriv_deriv_prop_lem L hz
  have h1 := ((has_deriv_deriv_prop_lem_2 L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq witt_subspace_eq_zero_lem_174
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma abelian_heights_eq_lem_1410 (X Y D Q : ℂ) (hY : Y ≠ 0) (h_eq_hyp_2202 : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * h_eq_hyp_2202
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

private lemma abelian_heights_eq_lem_2318 (X Y : ℂ) (hY : Y ≠ 0)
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

private lemma convex_measure_eventually_lem_108 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    absDef_188 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((abelian_heights_eq_lem_1982 W L).continuousAt.eventually_ne (by rw [abelian_heights_eq_lem_2128]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma deriv_ne_zero_lem_4 {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    absDef_188 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ artinGaloisDef_428 W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [abelian_heights_eq_lem_1024 W L hz, h, mul_zero]
  · rw [deriv_eq_lem_26, h]
    field_simp
    ring

private lemma convex_measure_le_lem_3172 (hW : IsAbelianHeightsEqPred336 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    abelianHeightsDef_548 W L z = abelianHeightsDef_786 W L z ^ 3 + W.a₁ * abelianHeightsDef_786 W L z * abelianHeightsDef_548 W L z +
      W.a₂ * abelianHeightsDef_786 W L z ^ 2 * abelianHeightsDef_548 W L z + W.a₃ * abelianHeightsDef_548 W L z ^ 2 +
      W.a₄ * abelianHeightsDef_786 W L z * abelianHeightsDef_548 W L z ^ 2 + W.a₆ * abelianHeightsDef_548 W L z ^ 3 := by
  filter_upwards [convex_measure_eventually_lem_108 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [abelian_heights_eq_zero_lem_66, abelian_heights_ne_zero_lem_224]
  obtain ⟨h_mem_hyp_3538, hy, -⟩ := deriv_ne_zero_lem_4 W L hz hg
  rw [abelian_heights_eq_lem_1374 W L hz, abelian_heights_eq_lem_2296 W L hz]
  exact abelian_heights_eq_lem_2318 W _ _ hy (abelian_heights_eq_lem_2476 W L hW h_mem_hyp_3538)

private lemma has_deriv_eq_lem_14 : HasDerivAt (abelianHeightsDef_786 W L) 1 0 := by
  have hX := (abelian_heights_eq_lem_3024 W L).differentiableAt.hasDerivAt
  have hY := (abelian_heights_eq_lem_1982 W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [abelian_heights_eq_lem_2128]; norm_num)
  have e : abelianHeightsDef_786 W L = fun z => -(z * absDef_580 W L z) / absDef_188 W L z := rfl
  rw [e]
  convert h using 1
  simp [abelian_heights_eq_lem_1758, abelian_heights_eq_lem_2128]

private lemma has_deriv_eventually_lem_4 (hW : IsAbelianHeightsEqPred336 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (abelianHeightsDef_786 W L) (1 - W.a₁ * abelianHeightsDef_786 W L z - W.a₂ * abelianHeightsDef_786 W L z ^ 2 -
      2 * W.a₃ * abelianHeightsDef_548 W L z - 2 * W.a₄ * abelianHeightsDef_786 W L z * abelianHeightsDef_548 W L z -
      3 * W.a₆ * abelianHeightsDef_548 W L z ^ 2) z := by
  filter_upwards [convex_measure_eventually_lem_108 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [abelian_heights_eq_zero_lem_66, abelian_heights_ne_zero_lem_224] using has_deriv_eq_lem_14 W L
  obtain ⟨h_mem_hyp_3538, hy, hD⟩ := deriv_ne_zero_lem_4 W L hz hg
  have hP := has_deriv_deriv_prop_lem L h_mem_hyp_3538
  have hX : HasDerivAt (artinGaloisDef_1550 W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (artinGaloisDef_428 W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((has_deriv_deriv_prop_lem_2 L h_mem_hyp_3538).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -artinGaloisDef_1550 W L u / artinGaloisDef_428 W L u) =ᶠ[𝓝 z] abelianHeightsDef_786 W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds h_mem_hyp_3538] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [abelian_heights_eq_lem_1374 W L hu0]
  rw [abelian_heights_eq_lem_1374 W L hz, abelian_heights_eq_lem_2296 W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine abelian_heights_eq_lem_1410 W _ _ _ _ hy rfl ?_ (abelian_heights_eq_lem_2476 W L hW h_mem_hyp_3538)
  rw [deriv_eq_lem_298 L h_mem_hyp_3538 hD, hW.1, artinGaloisDef_1550]
  ring

private lemma abs_eventually_lem_24 : ∀ᶠ z in 𝓝 (0 : ℂ), abelianHeightsDef_548 W L z = derivDef_30 W L z := by
  filter_upwards [convex_measure_eventually_lem_108 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [abelian_heights_ne_zero_lem_224, derivDef_30, L.lattice.zero_mem]
  obtain ⟨h_mem_hyp_3538, -, -⟩ := deriv_ne_zero_lem_4 W L hz hg
  simp only [derivDef_30, h_mem_hyp_3538, ↓reduceIte]
  rw [abelian_heights_eq_lem_2296 W L hz, artinGaloisDef_428, artinGaloisDef_1550, div_div_eq_mul_div]
  ring

end Derivative

theorem abelian_heights_eq_lem_1244 : IsHasSumCoeffEventuallyPred := by
  intro W L hW φ g h_ne_zero_hyp_34 hg
  have sg : MatrixLinearSumsNs g φ := hg
  have h_step_hyp_14684 : AnalyticAt ℂ g 0 := sg.core_arithmetic_le_lem_4
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using h_ne_zero_hyp_34
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using h_step_hyp_14684.continuousAt.tendsto
  set t := abelianHeightsDef_786 W L ∘ g
  set w := abelianHeightsDef_548 W L ∘ g
  have h_step_hyp_25864 : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (abelianHeightsDef_786 W L) (g 0) by rw [hg0]; exact abelian_heights_eq_lem_2894 W L).comp h_step_hyp_14684
  have h_step_hyp_43984 : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (abelianHeightsDef_548 W L) (g 0) by rw [hg0]; exact abelian_heights_eq_zero_lem_124 W L).comp h_step_hyp_14684
  have st := abelian_heights_prop_lem_588 h_step_hyp_25864
  have matrix_linear_eq_lem_2540 := abelian_heights_prop_lem_588 h_step_hyp_43984
  set core_arithmetic_eq_lem_17954 := abelianHeightsDef_688 t
  set ws := abelianHeightsDef_688 w
  refine ⟨(core_arithmetic_eq_lem_17954, ws), ?_, ?_, ?_⟩
  · unfold IsAbelianHeightsEqZeroPred10
    refine ⟨?_, ?_, ?_⟩
    · simp [core_arithmetic_eq_lem_17954, deriv_coeff_eq_lem_84, t, hg0, abelian_heights_eq_zero_lem_66]
    · simp [ws, deriv_coeff_eq_lem_84, w, hg0, abelian_heights_ne_zero_lem_224]
    · have artinGaloisDef_1286 := (((((st.pow 3).add (((abelian_heights_eq_lem_1798 W.a₁).mul st).mul matrix_linear_eq_lem_2540)).add
        (((abelian_heights_eq_lem_1798 W.a₂).mul (st.pow 2)).mul matrix_linear_eq_lem_2540)).add ((abelian_heights_eq_lem_1798 W.a₃).mul (matrix_linear_eq_lem_2540.pow 2))).add
        (((abelian_heights_eq_lem_1798 W.a₄).mul st).mul (matrix_linear_eq_lem_2540.pow 2))).add ((abelian_heights_eq_lem_1798 W.a₆).mul (matrix_linear_eq_lem_2540.pow 3))
      refine matrix_linear_eq_lem_2540.convex_measure_mem_lem_14 (artinGaloisDef_1286.congr ?_)
      filter_upwards [hgt.eventually (convex_measure_le_lem_3172 W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold IsDerivEqZeroPred4
    refine ⟨h_ne_zero_hyp_34, ?_⟩
    have sU := (((((abelian_heights_eq_lem_1798 1).core_arithmetic_prop_lem_12 ((abelian_heights_eq_lem_1798 W.a₁).mul st)).core_arithmetic_prop_lem_12
      ((abelian_heights_eq_lem_1798 W.a₂).mul (st.pow 2))).core_arithmetic_prop_lem_12
      (((abelian_heights_eq_lem_1798 2).mul (abelian_heights_eq_lem_1798 W.a₃)).mul matrix_linear_eq_lem_2540)).core_arithmetic_prop_lem_12
      ((((abelian_heights_eq_lem_1798 2).mul (abelian_heights_eq_lem_1798 W.a₄)).mul st).mul matrix_linear_eq_lem_2540)).core_arithmetic_prop_lem_12
      (((abelian_heights_eq_lem_1798 3).mul (abelian_heights_eq_lem_1798 W.a₆)).mul (matrix_linear_eq_lem_2540.pow 2))
    have e := (st.mvpoly_poly_deriv_mem_lem).convex_measure_mem_lem_14 ((sg.mvpoly_poly_deriv_mem_lem.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (has_deriv_eventually_lem_4 W L hW),
      h_step_hyp_14684.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact matrix_linear_eq_lem_2540.congr (hgt.eventually (abs_eventually_lem_24 W L))

end Corollaries
