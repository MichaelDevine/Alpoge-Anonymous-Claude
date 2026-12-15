module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
open CoreArithmeticNs3666 MatrixLinearNs370 ConvexMeasureNs2026

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

omit [CoreArithmeticNs176 X] in
theorem abs_le_lem_1556 {u w : X} (h : norm_integral_eq_of_measurable_lem u ^ 2 ≤ norm_integral_eq_of_measurable_lem w ^ 2) (h' : norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [abs_le_lem_16 u w]) (sq_nonneg _)))

theorem core_arithmetic_eq_lem_14750 {x y : X} {r : ℝ} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ r) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ r) (h : r ≤ norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.mid x y) ^ 2) :
    x = y := by
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm_integral_eq_of_measurable_lem _ ^ 2 ≤ (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem core_arithmetic_le_lem_3078 {x y : X} {r : ℝ} (hx : norm_integral_eq_of_measurable_lem x ^ 2 ≤ r) (hy : norm_integral_eq_of_measurable_lem y ^ 2 ≤ r) :
    norm_integral_eq_of_measurable_lem (CoreArithmeticNs176.mid x y) ^ 2 ≤ r := by
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm_integral_eq_of_measurable_lem _ ^ 2 ≤ (norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem core_arithmetic_le_lem_5748 {z x y : X} {r : ℝ} (hx : r ≤ tensorLiouvilleDef_126 z x) (hy : r ≤ tensorLiouvilleDef_126 z y) : r ≤ tensorLiouvilleDef_126 z (CoreArithmeticNs176.mid x y) := by
  rw [convex_measure_le_lem_1232, convex_measure_eq_lem_5064]
  push_cast
  linarith [convex_measure_le_lem_3684 z x y]

theorem core_arithmetic_le_lem_374 {t u y : X} {δ : ℝ} (h : norm_integral_eq_of_measurable_lem t ^ 2 ≤ tensorLiouvilleDef_126 t u) (sum_ne_zero_of_abs_lem : dist t y ≤ δ) :
    norm_integral_eq_of_measurable_lem y ^ 2 - 3 * norm_integral_eq_of_measurable_lem u * δ - δ ^ 2 ≤ tensorLiouvilleDef_126 u y := by
  have t0 := convex_measure_eq_zero_lem_728 t
  have u0 := convex_measure_eq_zero_lem_728 u
  have δ0 : 0 ≤ δ := dist_nonneg.trans sum_ne_zero_of_abs_lem
  have short : norm_integral_eq_of_measurable_lem t ≤ norm_integral_eq_of_measurable_lem u := by
    have := h.trans ((le_abs_self _).trans (abs_le_lem_606 t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have det_eq_lem_342 : norm_integral_eq_of_measurable_lem y ≤ norm_integral_eq_of_measurable_lem t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl sum_ne_zero_of_abs_lem)
  have sq := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 y) det_eq_lem_342 2
  have IsSumZmodLePred8 := (convex_measure_le_lem_66 u t y).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem u0)
  rw [convex_measure_eq_lem_500 u t] at IsSumZmodLePred8
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [CoreArithmeticNs176 X] in
theorem core_arithmetic_le_lem_4358 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm_integral_eq_of_measurable_lem w' ^ 2 ≤ tensorLiouvilleDef_126 u w') :
    norm_integral_eq_of_measurable_lem w ^ 2 ≤ tensorLiouvilleDef_126 u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' sum_ne_zero_of_abs_lem le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) sum_ne_zero_of_abs_lem zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((cont_eq_lem_206.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section CoreArithmeticNs2430
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem core_arithmetic_le_lem_1490 {z : OnePoint K → M.F} (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (z a) (z c)) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p {a, b, c} z s) ≤ norm_integral_eq_of_measurable_lem (z b) := by
  have zero : convexMeasureDef_844 p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [convex_measure_eq_lem_1262 p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), inj_eq_lem_210 p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, matrix_linear_eq_lem_3368]
    intro v core_arithmetic_eq_lem_15176 hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using core_arithmetic_eq_lem_15176
    exact Function.update_self ..
  have IsSumZmodLePred8 := sum_eq_zero_lem_60 p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at IsSumZmodLePred8
  exact IsSumZmodLePred8

theorem core_arithmetic_le_lem_5470 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : FilteredRingGrading.ConvexMeasureShiftNs V V') (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), FilteredRingGrading.WittSubspacePointsNs4 V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : norm_integral_eq_of_measurable_lem (submoduleDef p {a, b, c} z') ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : convexMeasureDef_844 p {a, b, c} z' a = convexMeasureDef_844 p {a, b, c} z a ⊞₂ V := by
    have := sum_mem_lem_820 p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp [*]
  have up := hV.convex_measure_iff_lem_230 (convexMeasureDef_844 p {a, b, c} z a)
  have pos := sum_le_lem_424 p {a, b, c} z a V'
  have matrixLinearDef_800 := (hV.polynomial_rings_iff_lem_330 _).1 (hk a (by simp))
  have coreArithmeticDef_352 := (hV.polynomial_rings_iff_lem_330 _).1 (hk b (by simp))
  have IsNormNormLePred := (hV.polynomial_rings_iff_lem_330 _).1 (hk c (by simp))
  have coreArithmeticDef_324 := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 V
  have short := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (core_arithmetic_le_lem_1490 p hab hac hbc matrix_linear_eq_lem_3368 a) 2
  rw [sum] at pos
  rw [convex_measure_eq_lem_500 V, convex_measure_eq_lem_500 V] at coreArithmeticDef_324
  refine (sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ?_
  rw [convex_measure_ne_lem_92 p _ _ a, keep, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem core_arithmetic_le_lem_2974 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ tensorLiouvilleDef_126 (r v) (convexMeasureDef_844 p N z s)) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 ≤ tensorLiouvilleDef_126 (submoduleDef p N z) (submoduleDef p N z') := by
  have H := convex_measure_eq_lem_3984 p N z
  refine H.eq.ge.trans (le_trans ?_ ((convex_measure_eq_lem_3984 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_) _
  have IsCombinatoricsGraphLtPred14 : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (r v)) (submoduleDef p N z) :=
    ge_of_tendsto' (ConvexMeasureNs1422.tendsto_eq_lem_522 _ _) fun s => by rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6696]; exact pos v core_arithmetic_eq_lem_15176 s
  rw [e v core_arithmetic_eq_lem_15176]
  linarith [ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (submoduleDef p N z) v (z v) (r v)]
end CoreArithmeticNs2430

section CombinatoricsGraphNs822
variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (a b c : M.F)

theorem core_arithmetic_ne_lem_2 : ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ≠ ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem core_arithmetic_eq_lem_8316 : primeDef_210 a b c ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = a := ite_eq_left rfl
theorem core_arithmetic_eq_lem_11588 : primeDef_210 a b c ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = b := by
  rw [primeDef_210, ite_eq_right core_arithmetic_ne_lem_2.symm, ite_eq_left rfl]
theorem core_arithmetic_eq_lem_1450 : primeDef_210 a b c OnePoint.infty = c := by
  rw [primeDef_210, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem core_arithmetic_lt_lem_372 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (AlgClosureLoc6 p)) : P (primeDef_210 a b c v) := by
  unfold primeDef_210
  split_ifs <;> assumption
theorem core_arithmetic_eq_lem_24418 (a' b' c' : M.F) (v : OnePoint (AlgClosureLoc6 p)) :
    primeDef_210 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = primeDef_210 a b c v ⊞₂ primeDef_210 a' b' c' v := by
  unfold primeDef_210
  split_ifs <;> rfl

variable {V V' : M.F} (hV : FilteredRingGrading.ConvexMeasureShiftNs V V') (matrixLinearDef_800 : FilteredRingGrading.WittSubspacePointsNs4 V V' a) (coreArithmeticDef_352 : FilteredRingGrading.WittSubspacePointsNs4 V V' b) (IsNormNormLePred : FilteredRingGrading.WittSubspacePointsNs4 V V' c)
include hV matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred
theorem core_arithmetic_le_lem_3062 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs a c) : norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 a b (c ⊞₂ V))) ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ b) := by
  classical
  have := core_arithmetic_le_lem_5470 p core_arithmetic_ne_lem_2 (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := primeDef_210 a b c)
    (z' := primeDef_210 a b (c ⊞₂ V)) hV (by rwa [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_1450]) (fun v _ => core_arithmetic_lt_lem_372 matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred v)
    (by rw [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_8316]) (by rw [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_11588]) (by rw [core_arithmetic_eq_lem_1450, core_arithmetic_eq_lem_1450])
  rw [core_arithmetic_eq_lem_11588] at this
  convert this
  ext v
  simp [primeDef_168]
theorem core_arithmetic_le_lem_4342 (matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs b c) : norm_integral_eq_of_measurable_lem (submoduleDef p (primeDef_168 p) (primeDef_210 a b (c ⊞₂ V))) ≤ norm_integral_eq_of_measurable_lem (V ⊞₂ a) := by
  classical
  have := core_arithmetic_le_lem_5470 p core_arithmetic_ne_lem_2.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := primeDef_210 a b c)
    (z' := primeDef_210 a b (c ⊞₂ V)) hV (by rwa [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_1450]) (fun v _ => core_arithmetic_lt_lem_372 matrixLinearDef_800 coreArithmeticDef_352 IsNormNormLePred v)
    (by rw [core_arithmetic_eq_lem_11588, core_arithmetic_eq_lem_11588]) (by rw [core_arithmetic_eq_lem_8316, core_arithmetic_eq_lem_8316]) (by rw [core_arithmetic_eq_lem_1450, core_arithmetic_eq_lem_1450])
  rw [core_arithmetic_eq_lem_8316] at this
  convert this
  ext v
  simp [primeDef_168, or_left_comm]
end CombinatoricsGraphNs822

theorem core_arithmetic_prop_of_prime_lem_54 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {Γ : Type} {Z : towerBound → Γ} {N : Finset (OnePoint (AlgClosureLoc6 p))}
    {z : OnePoint (AlgClosureLoc6 p) → W.M.F} (hz : ∀ v ∈ N, ConvexMeasureConeNs2 Z (z v)) (s) : ConvexMeasureConeNs2 Z (convexMeasureDef_844 p N z s) := fun g hg =>
  (convex_measure_prop_lem_1358 p _ _ _ (W.act.hom g) (W.prop_fld_1460 g Unit)).symm.trans (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 g hg)

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs688
