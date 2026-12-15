module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ModulesCoreArithmeticNs3798

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370 ConvexMeasureNs2026

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

omit [CoreArithmeticNs176 X] in
theorem abs_le_lem_1556 {u w : X} (h : norm_integral_eq_of_measurable_lem u ^ 2 ≤ norm_integral_eq_of_measurable_lem w ^ 2) (h' : norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), abs_le_lem_16 u w])

theorem core_arithmetic_eq_lem_14750 {x y : X} {r : ℝ} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ r) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ r)
    (h : r ≤ norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.mid x y) ^ 2) : x = y := by
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 x y 0
  simp only [dist_comm (0 : X), norm_integral_eq_of_measurable_lem] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem core_arithmetic_le_lem_3078 {x y : X} {r : ℝ} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ r) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ r) :
    norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.mid x y) ^ 2 ≤ r := by
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [norm_integral_eq_of_measurable_lem] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem core_arithmetic_le_lem_5748 {z x y : X} {r : ℝ} (hx : r ≤ tensorLiouvilleDef_126 z x) (hy : r ≤ tensorLiouvilleDef_126 z y) :
    r ≤ tensorLiouvilleDef_126 z (CoreArithmeticNs176.mid x y) := by
  have := cont_eq_lem_76 z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [CoreArithmeticNs176.mid]
  linarith

theorem core_arithmetic_le_lem_374 {t u y : X} {δ : ℝ} (h : norm_integral_eq_of_measurable_lem t ^ 2 ≤ tensorLiouvilleDef_126 t u) (sum_ne_zero_of_abs_lem : dist t y ≤ δ) :
    norm_integral_eq_of_measurable_lem y ^ 2 - 3 * norm_integral_eq_of_measurable_lem u * δ - δ ^ 2 ≤ tensorLiouvilleDef_126 u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans sum_ne_zero_of_abs_lem
  have core_arithmetic_eq_lem_19620 : norm_integral_eq_of_measurable_lem t ≤ norm_integral_eq_of_measurable_lem u := by
    nlinarith [abs_le.1 (abs_le_lem_606 t u), convex_measure_eq_zero_lem_728 t, convex_measure_eq_zero_lem_728 u]
  have hy : norm_integral_eq_of_measurable_lem y ≤ norm_integral_eq_of_measurable_lem t + δ := by unfold norm_integral_eq_of_measurable_lem; linarith [dist_triangle y t 0, dist_comm y t]
  rw [convex_measure_eq_lem_500] at h
  nlinarith [convex_measure_le_lem_66 u t y, mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 u), convex_measure_eq_zero_lem_728 y]

omit [CoreArithmeticNs176 X] in
theorem core_arithmetic_le_lem_4358 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm_integral_eq_of_measurable_lem w' ^ 2 ≤ tensorLiouvilleDef_126 u w') :
    norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 u w := by
  choose! w' sum_ne_zero_of_abs_lem bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => sum_ne_zero_of_abs_lem t ht.1 ht.2) lin
  have ci : Continuous fun x : X => tensorLiouvilleDef_126 u x :=
    cont_eq_lem_206.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => norm_integral_eq_of_measurable_lem x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section CoreArithmeticNs2430
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem core_arithmetic_le_lem_1490 {z : OnePoint K → M.F} (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (z a) (z c)) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p {a, b, c} z s) ≤ norm_integral_eq_of_measurable_lem (z b) := by
  set z₀ := Function.update z b 0
  have zero : convexMeasureDef_844 p {a, b, c} z₀ s = 0 := by
    rw [convex_measure_eq_lem_1262 p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v core_arithmetic_eq_lem_15176 hn => by
      obtain rfl : v = b := by simp at core_arithmetic_eq_lem_15176 hn; tauto
      simp [z₀], inj_eq_lem_210 p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact matrix_linear_eq_lem_3368
  simpa [hab, hac, hbc, z₀, norm_integral_eq_of_measurable_lem, hbc.symm, zero] using sum_eq_zero_lem_60 p {a, b, c} z z₀ s

theorem core_arithmetic_le_lem_5470 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : FilteredRingGrading.ConvexMeasureShiftNs V V')
    (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), FilteredRingGrading.WittSubspacePointsNs4 V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : norm_integral_eq_of_measurable_lem (submoduleDef p {a, b, c} z') ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := convexMeasureDef_844 p N z a
  have shift : convexMeasureDef_844 p N z' a = h ⊞₂ V := by
    have e := sum_mem_lem_820 p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine convex_measure_eq_zero_lem_892 p N z' _ a fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp [*]
  have sum := sum_le_lem_424 p N z a V'
  have coreArithmeticDef_324 := convex_measure_le_lem_3684 V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from matrix_linear_eq_lem_3368, show tensorLiouvilleDef_126 V (0 : M.F) = 0 by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem]] at coreArithmeticDef_324
  simp [N, hab, hac, hbc] at sum
  have prod : tensorLiouvilleDef_126 h V ≤ tensorLiouvilleDef_126 (z b) V := by
    linarith [(hV.polynomial_rings_iff_lem_330 _).1 (hk a (by simp [N])), (hV.polynomial_rings_iff_lem_330 _).1 (hk b (by simp [N])),
      (hV.polynomial_rings_iff_lem_330 _).1 (hk c (by simp [N])), convex_measure_eq_lem_500 V (z a),
      convex_measure_eq_lem_500 V (z c), convex_measure_le_lem_3018 hV h]
  rw [convex_measure_ne_lem_92 p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ?_
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 V (z b)]
  nlinarith [convex_measure_eq_zero_lem_728 h, core_arithmetic_le_lem_1490 p hab hac hbc matrix_linear_eq_lem_3368 a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem core_arithmetic_le_lem_2974 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ tensorLiouvilleDef_126 (r v) (convexMeasureDef_844 p N z s)) :
    norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p N z) (submoduleDef p N z') := by
  have H := convex_measure_eq_lem_3984 p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have h_le_hyp_4930 : ∀ v ∈ N, 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (r v)) (submoduleDef p N z) := fun v core_arithmetic_eq_lem_15176 =>
    ge_of_tendsto' (ConvexMeasureNs1422.tendsto_eq_lem_522 _ _) fun s => by
      rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696]; exact pos v core_arithmetic_eq_lem_15176 s
  have step : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (z' v) (submoduleDef p N z) := fun v core_arithmetic_eq_lem_15176 => by
    rw [e v core_arithmetic_eq_lem_15176]; linarith [ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (submoduleDef p N z) v (z v) (r v), h_le_hyp_4930 v core_arithmetic_eq_lem_15176]
  have deg : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (submoduleDef p N z) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z' (submoduleDef p N z) := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (convex_measure_eq_lem_3984 p N z').le _ H.fin]

end CoreArithmeticNs2430

section CombinatoricsGraphNs822
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (a b c : M.F)

theorem core_arithmetic_ne_lem_2 : ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ≠ ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem core_arithmetic_eq_lem_8316 : primeDef_210 a b c ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = a := by
  simp [primeDef_210]

theorem core_arithmetic_eq_lem_11588 : primeDef_210 a b c ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = b := by
  simp [primeDef_210]

theorem core_arithmetic_eq_lem_1450 : primeDef_210 a b c OnePoint.infty = c := by
  simp [primeDef_210]

variable {a b c}
theorem core_arithmetic_lt_lem_372 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (AlgClosureLoc6 p)) :
    P (primeDef_210 a b c v) := by
  unfold primeDef_210; split_ifs <;> assumption

theorem core_arithmetic_eq_lem_24418 (a' b' c' : M.F) (v : OnePoint (AlgClosureLoc6 p)) :
    primeDef_210 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = primeDef_210 a b c v ⊞₂ primeDef_210 a' b' c' v := by
  unfold primeDef_210; split_ifs <;> rfl

variable {V V' : M.F} (hV : FilteredRingGrading.ConvexMeasureShiftNs V V') (matrixLinearDef_800 : FilteredRingGrading.WittSubspacePointsNs4 V V' a) (coreArithmeticDef_352 : FilteredRingGrading.WittSubspacePointsNs4 V V' b)
  (IsNormNormLePred : FilteredRingGrading.WittSubspacePointsNs4 V V' c)
include hV matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred

theorem core_arithmetic_le_lem_3062 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs a c) :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 a b (c ⊞₂ V))) ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ b) := by
  classical
  have := core_arithmetic_le_lem_5470 p core_arithmetic_ne_lem_2 (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := primeDef_210 a b c) (z' := primeDef_210 a b (c ⊞₂ V)) hV (by rwa [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_1450])
    (fun v _ => core_arithmetic_lt_lem_372 matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred v) (by simp [primeDef_210]) (by simp [primeDef_210]) (by simp [primeDef_210])
  rw [core_arithmetic_eq_lem_11588] at this
  convert this using 4
  unfold primeDef_168; rfl

theorem core_arithmetic_le_lem_4342 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs b c) :
    norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 a b (c ⊞₂ V))) ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ a) := by
  classical
  have := core_arithmetic_le_lem_5470 p core_arithmetic_ne_lem_2.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := primeDef_210 a b c) (z' := primeDef_210 a b (c ⊞₂ V)) hV (by rwa [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_1450])
    (fun v _ => core_arithmetic_lt_lem_372 matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred v) (by simp [primeDef_210]) (by simp [primeDef_210]) (by simp [primeDef_210])
  rw [core_arithmetic_eq_lem_8316, Finset.insert_comm] at this
  convert this using 4
  unfold primeDef_168; rfl

end CombinatoricsGraphNs822

theorem core_arithmetic_prop_of_prime_lem_54 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} {Z : towerBound → Γ}
    {N : Finset (OnePoint (AlgClosureLoc6 p))} {z : OnePoint (AlgClosureLoc6 p) → W.M.F} (hz : ∀ v ∈ N, ConvexMeasureConeNs2 Z (z v))
    (s) : ConvexMeasureConeNs2 Z (convexMeasureDef_844 p N z s) := fun g hg =>
  (convex_measure_prop_lem_1358 p N z s (W.act.hom g) (W.prop_fld_1460 g Unit)).symm.trans
    (convex_measure_eq_zero_lem_892 p N _ _ s fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 g hg)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
