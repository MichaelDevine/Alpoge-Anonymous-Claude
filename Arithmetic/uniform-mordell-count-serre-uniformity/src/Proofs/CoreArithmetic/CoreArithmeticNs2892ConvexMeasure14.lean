module

public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638
public import Proofs.CoreArithmetic.CoreArithmeticNs2892CoreArithmeticNs232
import Proofs.CoreArithmetic.CoreArithmeticNs2892TendstoEventually46

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R}

def convexMeasureDef_14 (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem zmod_eq_of_inj_lem_24 (k : ℕ) : Function.Injective (convexMeasureDef_14 k) := fun v w h => by
  simp only [convexMeasureDef_14] at h
  exact Fin.ext (by omega)

def den : CoreArithmeticNs226 → convexMeasureDef_58
  | .fin _ => 1
  | .inf u => IsAbelianHeightsLePred24 u
theorem zmod_eq_lem_400 (𝔭 : CoreArithmeticNs226) (X Y : convexMeasureDef_416) : 𝔭.sum_eq_lem_32 X Y = den 𝔭 • X + 𝔭.sumDef_10 • Y := by
  cases 𝔭 <;> simp [CoreArithmeticNs226.sum_eq_lem_32, den, CoreArithmeticNs226.sumDef_10]
theorem coprime_eventually_lem_4 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) : R.ConvexMeasureNs88 𝔭.sumDef_10 ∧ R.ConvexMeasureNs88 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, ConvexMeasureNs2052.abs_eq_lem_138 1⟩, ⟨ConvexMeasureNs2052.abs_eq_lem_138 1, h.2.1⟩]
theorem coprime_eventually_lem_6 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.sumDef_10 i) (den 𝔭 i) ∧ ∀ v, 𝔭.sumDef_10 i ≠ convexMeasureDef_14 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendsto_log_eq_lem_6 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_log_le_lem_10

theorem core_arithmetic_prop_of_tendsto_lem_24 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.CoreArithmeticNs42 y x.1) (hz : S.CoreArithmeticNs42 z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254 ^ 2 -
      k * (L i * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z i).matrix_linear_eq_lem_3254 * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i).matrix_linear_eq_lem_3254) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * norm_integral_eq_of_measurable_lem x ^ 2 - k * (l * norm_integral_eq_of_measurable_lem c * norm_integral_eq_of_measurable_lem x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_524 hy).2.1
  have nz := (ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_524 hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1).sub ((ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.MatrixLinearNs1638 Z α γ w (k + 1) (convexMeasureDef_14 k) a)

abbrev IsMatrixLinearLePred72 (S : ConvexMeasureNs30 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem core_arithmetic_prop_lem_42 (i : ℕ) : CoreArithmeticNs232 S.d (F.E i) (IsMatrixLinearLePred72 S a i) (S.d.D (F.hasDerivDef_8 i)) (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (F.hasDerivDef_8 i).matrix_linear_eq_lem_3254) where
  submoduleZmodDef_2 v := by rw [F.submoduleZmodDef_2, convexMeasureDef_14, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.convex_measure_eq_lem_2552 _ (F.rep.1.fin i)
  norm v := by
    have matrix_linear_eq_lem_3254 : (F.g v i • F.hasDerivDef_8 i).matrix_linear_eq_lem_3254 = F.g v i • (F.hasDerivDef_8 i).matrix_linear_eq_lem_3254 := by
      rw [ConvexMeasureNs210.convex_measure_eq_lem_14, FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureNs210.convex_measure_eq_lem_6816]; rfl
    rw [F.z, matrix_linear_eq_lem_3254, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← dist_smul (F.g v i) (F.hasDerivDef_8 i).matrix_linear_eq_lem_3254 0, ConvexMeasureNs210.convex_measure_eq_lem_14 _ _ 0,
      ConvexMeasureNs210.convex_measure_eq_zero_lem_490]

theorem tendsto_eq_lem_26 (i : ℕ) : (F.E i).z 0 = F.hasDerivDef_8 i := by
  rw [F.z, F.combinatorics_graph_ne_zero_lem_238 0 rfl, Pi.one_apply, one_smul]

theorem tendsto_eq_lem_114 : Tendsto (fun i => logDef_2 S.c₀ (k + 1) (IsMatrixLinearLePred72 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.convex_measure_eq_lem_4866]
  exact tendsto_eq_lem_102 _ _ _ (core_arithmetic_eventually_lem S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem core_arithmetic_le_lem_4024 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (u i, 1))) :
    (CoreArithmeticNs226.fin u).depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * ((CoreArithmeticNs226.fin u).depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ (CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.fin u)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have zero : (CoreArithmeticNs226.fin 1).depth R = 0 := by
    simpa [CoreArithmeticNs226.depth, CoreArithmeticNs226.u, ConvexMeasureNs2052.matrix_linear_le_lem_4] using ConvexMeasureNs2052.artin_galois_eventually_lem_6 (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have wittSubspaceDef_534 := S.witt_subspace_eq_lem_526 u 1 u 1 x (S.convex_measure_le_lem_8 a (S.K Z w)) (by simp) hu zero (ConvexMeasureNs2052.abs_eq_lem_138 1) (by simp)
  rw [Nat.cast_one, one_smul] at wittSubspaceDef_534
  rw [← wittSubspaceDef_534]
  refine core_arithmetic_prop_of_tendsto_lem_24 hy F.rep (tendsto_log_eq_lem_6 hu).1 (S.tendsto_eq_lem_308 hu.2.1 hy F.rep) (tendsto_eq_lem_114 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [tendsto_eq_lem_26, CoreArithmeticNs226.u] using (core_arithmetic_prop_lem_42 F i).fin S.hA.val_fld_4950 hi

theorem core_arithmetic_le_lem_5420 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (1, u i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) :
    (CoreArithmeticNs226.inf u).depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * ((CoreArithmeticNs226.inf u).depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.inf u)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ((k + 1) * IsMatrixLinearLePred72 S a i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (F.hasDerivDef_8 i) (IsMatrixLinearLePred72 S a i) ∧
      (((k + 1) * IsMatrixLinearLePred72 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (IsMatrixLinearLePred72 S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, core_arithmetic_eventually_lem S (2 * a)] with i e hi hr
    have matrix_linear_mem_of_mvpoly_poly_lem_134 : (((k + 1) * IsMatrixLinearLePred72 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, matrix_linear_mem_of_mvpoly_poly_lem_134, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) matrix_linear_mem_of_mvpoly_poly_lem_134, ?_⟩
    · simpa [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, IsMatrixLinearLePred72] using e.2
    · simpa only [tendsto_eq_lem_26, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendsto_log_eq_lem_6 hu).1.mul
    ((S.abs_eq_lem_1398 hu).logAbsSumDef_2 x (S.convex_measure_le_lem_8 a (S.K Z w)) y F.hasDerivDef_8 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine core_arithmetic_prop_of_tendsto_lem_24 hy F.rep (tendsto_log_eq_lem_6 hu).1
    (G := fun i => S.d.logAbsSumDef_2 (y i) (F.hasDerivDef_8 i) ((k + 1) * IsMatrixLinearLePred72 S a i) (IsMatrixLinearLePred72 S a i) (u i)) (lim.congr' ?_)
    (tendsto_eq_lem_114 F) k ?_
  · filter_upwards [log] with i hi
    simp only [CoreArithmeticNs226.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [tendsto_eq_lem_26, CoreArithmeticNs226.u] using (core_arithmetic_prop_lem_42 F i).convex_measure_prop_lem_8 S.hA.val_fld_4950 hi

theorem core_arithmetic_le_lem_3308 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (𝔭.sumDef_10 i, den 𝔭 i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) :
    𝔭.depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.K Z w) * norm_integral_eq_of_measurable_lem x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have main : 𝔭.depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ 𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
    cases 𝔭
    exacts [core_arithmetic_le_lem_4024 F h hy (e.mono fun _ => And.left), core_arithmetic_le_lem_5420 F h hy e]
  have depth := (tendsto_log_eq_lem_6 h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.convex_measure_le_lem_1958 a _, S.convex_measure_exists_lem_336 hy, F.ht]

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
