module
public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

namespace ConvexMeasureNs536
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem convex_measure_le_lem_3570 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hρ : ρ ≤ ρ') : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ' := by
  have hc : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  exact ⟨h.1, top_le_iff.1 (h.2.1.ge.trans (y.anti (by linarith))),
    le_bot_iff.1 ((y.anti (by linarith)).trans h.2.2.le)⟩

theorem convex_measure_le_lem_210 {A : ConvexMeasureNs210 K} {y : A.M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (g : SchemesCurvesNs400) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.matrix_linear_eq_lem_120 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _),
    (congrArg _ h.2.2).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _)⟩

theorem convex_measure_prop_lem_1310 {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.TensorLiouvilleNs118 lam c y) (hc : c ≤ c') :
    A.TensorLiouvilleNs118 lam c' y :=
  fun J => ⟨(h J).1, convex_measure_le_lem_3570 (h J).2 (Nat.mul_le_mul_right _ hc)⟩

theorem convex_measure_eq_lem_3458 {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.TensorLiouvilleNs118 lam c y) (g : ProjectiveVarieties) :
    A.TensorLiouvilleNs118 lam c fun i => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g i) (y i) :=
  fun J => ⟨(h J).1.matrix_linear_eq_lem_120 _, convex_measure_le_lem_210 (h J).2 (g J)⟩
end ConvexMeasureNs536

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_16 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_eventually_lem_44.mono_left R.hU)

theorem convex_measure_eventually_lem_86 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_eventually_lem_16.eventually_ge_atTop 1

theorem convex_measure_eventually_lem_66 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.exp_le_lem_62, (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  refine ⟨?_, by
    simpa using Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (show (1 / 10 : ℝ) ≤ 1 by norm_num)⟩
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num

variable {S}
theorem CoreArithmeticNs42.convex_measure_eventually_lem {x : S.convexMeasureDef_686} {y : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i)) ∧ S.A.TensorLiouvilleNs118 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine .of_bound (c : ℝ) ?_
    filter_upwards [S.convex_measure_eventually_lem_66, S.convex_measure_eventually_lem_86] with i hi h1
    rw [Real.norm_natCast, Real.norm_eq_abs]
    calc (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
      _ ≤ c * (S.lam i : ℝ) ^ 2 := by gcongr; nlinarith
      _ ≤ c * |R.J i ^ (1 / 10 : ℝ)| := by gcongr; exact hi.1.trans (le_abs_self _)
  obtain ⟨y', adm, convexMeasureDef_462, statement_type_bridge⟩ :=
    S.convex_measure_eventually_lem_124 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) matrix_linear_mem_of_mvpoly_poly_lem_134 h.1.mean h.1.height
  refine ⟨y', h.tensor_liouville_prop_lem_4 adm ?_, convexMeasureDef_462,
    fun i => ⟨adm.fin i, ConvexMeasureNs536.convex_measure_le_lem_3570 (convexMeasureDef_462 i) (hρ i)⟩, statement_type_bridge⟩
  exact tendsto_const_nhds.congr' (statement_type_bridge.mono fun i hi => by simp only [hi, dist_self, zero_div])

theorem convex_measure_exists_lem_46 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ S.A.TensorLiouvilleNs118 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, rep, ht, convexMeasureDef_462⟩ := S.convex_measure_exists_lem_448 hx
  refine ⟨y, rep, ht, fun i => ⟨rep.1.fin i, ConvexMeasureNs536.convex_measure_le_lem_3570 (convexMeasureDef_462 i) (Nat.ceil_le.2 ?_)⟩⟩
  exact_mod_cast mul_le_mul_of_nonneg_right (Nat.le_ceil (a : ℝ)) (Nat.cast_nonneg (S.lam i))

theorem convex_measure_exists_lem_30 {x z : S.X} (hx : x ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a) (hz : z ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a) :
    ∃ c y y', 1 ≤ c ∧ S.CoreArithmeticNs42 y x.1 ∧ S.CoreArithmeticNs42 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.TensorLiouvilleNs118 S.lam c y ∧ S.A.TensorLiouvilleNs118 S.lam c y' := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, ry, hy, IsMatrixSumEqPred2⟩ := convex_measure_exists_lem_46 ha
  obtain ⟨y', h_step_hyp_10512, hy', h_step_hyp_5202⟩ := convex_measure_exists_lem_46 hb
  exact ⟨max 1 (max ⌈(a : ℝ)⌉₊ ⌈(b : ℝ)⌉₊), y, y', le_max_left _ _, ry, h_step_hyp_10512, hy, hy',
    ConvexMeasureNs536.convex_measure_prop_lem_1310 IsMatrixSumEqPred2 (le_max_of_le_right (le_max_left _ _)),
    ConvexMeasureNs536.convex_measure_prop_lem_1310 h_step_hyp_5202 (le_max_of_le_right (le_max_right _ _))⟩

theorem convex_measure_mem_lem_76 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.CoreArithmeticNs42 y x.1) (sl : S.A.TensorLiouvilleNs118 S.lam c y) :
    x ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a :=
  Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => by
    simpa only [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] using (sl i).2⟩

theorem convex_measure_eq_of_cont_lem_18 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  have eq : Set.EqOn f g (⋃ a, S.core_arithmetic_eq_lem_244 a) := fun x hx => by
    obtain ⟨y, ry, -, IsMatrixSumEqPred2⟩ := convex_measure_exists_lem_46 (Set.mem_iUnion.1 hx).choose_spec
    exact h x _ y ry IsMatrixSumEqPred2
  exact congrFun (Continuous.ext_on S.convex_measure_eq_lem_4594 hf hg eq) x

theorem convex_measure_eq_of_cont_lem_32 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.CoreArithmeticNs42 y x.1 → S.CoreArithmeticNs42 y' z.1 → S.A.TensorLiouvilleNs118 S.lam c y →
      S.A.TensorLiouvilleNs118 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  have eq : Set.EqOn f g ((⋃ a, S.core_arithmetic_eq_lem_244 a) ×ˢ (⋃ a, S.core_arithmetic_eq_lem_244 a)) := fun p hp => by
    obtain ⟨c, y, y', -, ry, h_step_hyp_10512, -, -, IsMatrixSumEqPred2, h_step_hyp_5202⟩ := convex_measure_exists_lem_30 hp.1 hp.2
    exact h p.1 p.2 c y y' ry h_step_hyp_10512 IsMatrixSumEqPred2 h_step_hyp_5202
  exact congrFun (Continuous.ext_on (S.convex_measure_eq_lem_4594.prod S.convex_measure_eq_lem_4594) hf hg eq) (x, z)

theorem convex_measure_eq_lem_2386 (g : ProjectiveVarieties) : Isometry fun x : S.X => g • x := by
  refine Isometry.of_dist_eq fun x z => ?_
  show dist (S.convexMeasureDef_390 g x.1) (S.convexMeasureDef_390 g z.1) = dist x.1 z.1
  refine tendsto_nhds_unique (((S.prime_eq_lem_232 x).matrix_linear_eq_lem_120 g).1.tendsto_eq_lem_554 ((S.prime_eq_lem_232 z).matrix_linear_eq_lem_120 g).1)
    (((S.prime_eq_lem_232 x).tendsto_eq_lem_554 (S.prime_eq_lem_232 z)).congr fun i => ?_)
  exact congrArg (· / (S.lam i : ℝ)) ((S.A.toConvexMeasureNs210.convex_measure_eq_lem_2734 (g i)).dist_eq _ _).symm

theorem ConvexMeasureNs1254.CoreArithmeticNs134.cont_eq_lem_224 {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134) : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x z => by simpa using h.prop_fld_1490 x z).continuous
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
