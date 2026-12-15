module

public import Proofs.ConvexMeasure.HeightsAbsExists286
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

namespace ConvexMeasureNs536
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ ρ' : ℕ}

theorem convex_measure_le_lem_3570 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (hρ : ρ ≤ ρ') : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ' := by
  have h_le_hyp_10960 : (ρ : ℝ) ≤ ρ' := by exact_mod_cast hρ
  refine ⟨h.1, top_le_iff.1 (h.2.1 ▸ y.anti (neg_le_neg h_le_hyp_10960)), le_bot_iff.1 (h.2.2 ▸ y.anti ?_)⟩
  linarith

theorem convex_measure_le_lem_210 {A : ConvexMeasureNs210 K} {y : A.M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (g : SchemesCurvesNs400) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.matrix_linear_eq_lem_120 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [A.convex_measure_eq_lem_2926, A.convex_measure_eq_lem_2926, ← h.1 a]
  · rw [A.convex_measure_eq_lem_2926, h.2.1]; exact map_top _
  · rw [A.convex_measure_eq_lem_2926, h.2.2]; exact map_bot _

theorem convex_measure_prop_lem_1310 {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c c' : ℕ} {y : ℕ → A.M.F} (h : A.TensorLiouvilleNs118 lam c y) (hc : c ≤ c') :
    A.TensorLiouvilleNs118 lam c' y := fun i => ⟨(h i).1, convex_measure_le_lem_3570 (h i).2 (Nat.mul_le_mul_right _ hc)⟩

theorem convex_measure_eq_lem_3458 {A : MatrixLinearNs110} {lam : ℕ → ℕ} {c : ℕ} {y : ℕ → A.M.F} (h : A.TensorLiouvilleNs118 lam c y) (g : ProjectiveVarieties) :
    A.TensorLiouvilleNs118 lam c fun i => A.toConvexMeasureNs210.matrix_linear_eq_lem_120 (g i) (y i) := fun i => ⟨(h i).1.matrix_linear_eq_lem_120 _, convex_measure_le_lem_210 (h i).2 _⟩
end ConvexMeasureNs536

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_16 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_eventually_lem_44.mono_left R.hU)

theorem convex_measure_eventually_lem_86 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i := S.tendsto_eventually_lem_16.eventually_ge_atTop 1

theorem convex_measure_eventually_lem_66 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i ^ (1 / 10 : ℝ) ∧
    R.J i ^ (1 / 10 : ℝ) ≤ R.J i := by
  filter_upwards [R.hU S.exp_le_lem_62, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  constructor
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  · simpa using Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (show (1 / 10 : ℝ) ≤ 1 by norm_num)

variable {S}
theorem CoreArithmeticNs42.convex_measure_eventually_lem {x : S.convexMeasureDef_686} {y : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) {ρ : ℕ → ℕ} {c : ℕ}
    (hy : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i)) (hρ : ∀ i, ρ i ≤ c * S.lam i) :
    ∃ y', S.CoreArithmeticNs42 y' x ∧ (∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i)) ∧ S.A.TensorLiouvilleNs118 S.lam c y' ∧
      ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    refine IsBigO.of_bound c ?_
    filter_upwards [S.convex_measure_eventually_lem_66, S.convex_measure_eventually_lem_86] with i hi h1
    have h₁ : (ρ i : ℝ) ≤ c * S.lam i := by exact_mod_cast hρ i
    have h₂ : (S.lam i : ℝ) ≤ ‖R.J i ^ (1 / 10 : ℝ)‖ := le_trans (by nlinarith) (hi.1.trans (le_abs_self _))
    rw [Real.norm_natCast]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  obtain ⟨y', adm, convexMeasureDef_462, e⟩ := convex_measure_eventually_lem_124 y ρ (hy.mono fun i hi => ⟨h.1.fin i, hi⟩) matrix_linear_mem_of_mvpoly_poly_lem_134 h.1.mean h.1.height
  refine ⟨y', h.tensor_liouville_prop_lem_4 adm (tendsto_const_nhds.congr' ?_), convexMeasureDef_462,
    fun i => ⟨adm.fin i, ConvexMeasureNs536.convex_measure_le_lem_3570 (convexMeasureDef_462 i) (hρ i)⟩, e⟩
  filter_upwards [e] with i hi
  rw [hi, dist_self, zero_div]

theorem convex_measure_exists_lem_46 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ S.A.TensorLiouvilleNs118 S.lam ⌈(a : ℝ)⌉₊ y := by
  obtain ⟨y, h, hD, convexMeasureDef_462⟩ := S.convex_measure_exists_lem_448 hx
  refine ⟨y, h, hD, fun i => ⟨h.1.fin i, ConvexMeasureNs536.convex_measure_le_lem_3570 (convexMeasureDef_462 i) (Nat.ceil_le.2 ?_)⟩⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem convex_measure_exists_lem_30 {x z : S.X} (hx : x ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a) (hz : z ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a) :
    ∃ c y y', 1 ≤ c ∧ S.CoreArithmeticNs42 y x.1 ∧ S.CoreArithmeticNs42 y' z.1 ∧ S.ht y = S.D x ∧ S.ht y' = S.D z ∧
      S.A.TensorLiouvilleNs118 S.lam c y ∧ S.A.TensorLiouvilleNs118 S.lam c y' := by
  obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨y, h, hD, sl⟩ := convex_measure_exists_lem_46 hx
  obtain ⟨y', h', hD', sl'⟩ := convex_measure_exists_lem_46 hz
  exact ⟨⌈(a : ℝ)⌉₊ + ⌈(a' : ℝ)⌉₊ + 1, y, y', by omega, h, h', hD, hD', ConvexMeasureNs536.convex_measure_prop_lem_1310 sl (by omega),
    ConvexMeasureNs536.convex_measure_prop_lem_1310 sl' (by omega)⟩

theorem convex_measure_mem_lem_76 {x : S.X} {y : ℕ → S.A.M.F} {c : ℕ} (h : S.CoreArithmeticNs42 y x.1) (sl : S.A.TensorLiouvilleNs118 S.lam c y) :
    x ∈ ⋃ a, S.core_arithmetic_eq_lem_244 a := by
  refine Set.mem_iUnion.2 ⟨c, y, h, .of_forall fun i => ?_⟩
  have := (sl i).2
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast]

theorem convex_measure_eq_of_cont_lem_18 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x : S.X) c y, S.CoreArithmeticNs42 y x.1 → S.A.TensorLiouvilleNs118 S.lam c y → f x = g x) (x : S.X) :
    f x = g x := by
  refine congrFun (Continuous.ext_on S.convex_measure_eq_lem_4594 hf hg fun x hx => ?_) x
  obtain ⟨c, y, -, -, hy, -, -, -, sl, -⟩ := convex_measure_exists_lem_30 hx hx
  exact h x c y hy sl

theorem convex_measure_eq_of_cont_lem_32 {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : S.X × S.X → Y} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ (x z : S.X) c y y', S.CoreArithmeticNs42 y x.1 → S.CoreArithmeticNs42 y' z.1 → S.A.TensorLiouvilleNs118 S.lam c y →
      S.A.TensorLiouvilleNs118 S.lam c y' → f (x, z) = g (x, z)) (x z : S.X) : f (x, z) = g (x, z) := by
  refine congrFun (Continuous.ext_on (S.convex_measure_eq_lem_4594.prod S.convex_measure_eq_lem_4594) hf hg fun p hp => ?_) (x, z)
  obtain ⟨c, y, y', -, hy, hy', -, -, sl, sl'⟩ := convex_measure_exists_lem_30 hp.1 hp.2
  exact h p.1 p.2 c y y' hy hy' sl sl'

theorem convex_measure_eq_lem_2386 (g : ProjectiveVarieties) : Isometry fun x : S.X => g • x := Isometry.of_dist_eq fun x z => by
  have e : ∀ x z : S.X, ConvexMeasureNs1358.tensorLiouvilleDef_126 (g • x) (g • z) = ConvexMeasureNs1358.tensorLiouvilleDef_126 x z := fun x z => S.convex_measure_eq_lem_7086 g x.1 z.1
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ConvexMeasureNs1358.integral_eq_lem_174, ConvexMeasureNs1358.integral_eq_lem_174, e, e, e]

theorem ConvexMeasureNs1254.CoreArithmeticNs134.cont_eq_lem_224 {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134) : Continuous v.ν :=
  (LipschitzWith.of_dist_le' (K := 1) fun x y => by simpa using h.prop_fld_1490 x y).continuous
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
