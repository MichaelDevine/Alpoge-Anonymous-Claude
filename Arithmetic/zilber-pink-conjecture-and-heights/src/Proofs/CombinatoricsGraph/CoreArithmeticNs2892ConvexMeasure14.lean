module
public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638Part2
public import Proofs.WittSubspace.CoreArithmeticNs2892CoreArithmeticNs232
import Proofs.CoreArithmetic.CoreArithmeticNs2892TendstoEventually46Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs2892
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R}

def convexMeasureDef_14 (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem zmod_eq_of_inj_lem_24 (k : ℕ) : Function.Injective (convexMeasureDef_14 k) := fun v w h => by
  simp only [convexMeasureDef_14, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : CoreArithmeticNs226 → convexMeasureDef_58
  | .fin _ => 1
  | .inf u => IsAbelianHeightsLePred24 u
theorem zmod_eq_lem_400 (𝔭 : CoreArithmeticNs226) (X Y : convexMeasureDef_416) : 𝔭.sum_eq_lem_32 X Y = den 𝔭 • X + 𝔭.sumDef_10 • Y := by
  cases 𝔭 <;> simp [CoreArithmeticNs226.sum_eq_lem_32, CoreArithmeticNs226.sumDef_10, den]
theorem coprime_eventually_lem_4 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) : R.ConvexMeasureNs88 𝔭.sumDef_10 ∧ R.ConvexMeasureNs88 (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, ConvexMeasureNs2052.abs_eq_lem_138 1⟩
  | inf u => exact ⟨ConvexMeasureNs2052.abs_eq_lem_138 1, h.2.1⟩
theorem coprime_eventually_lem_6 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.sumDef_10 i) (den 𝔭 i) ∧ ∀ v, 𝔭.sumDef_10 i ≠ convexMeasureDef_14 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    simp only [CoreArithmeticNs226.sumDef_10, den, convexMeasureDef_14, IsAbelianHeightsLePred24, CoreArithmeticNs226.u, Pi.one_apply, mul_one] at core_arithmetic_eq_lem_15176 hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · simp only [den, IsAbelianHeightsLePred24, CoreArithmeticNs226.u] at hi ⊢
      omega
    · simp only [CoreArithmeticNs226.sumDef_10, den, convexMeasureDef_14, IsAbelianHeightsLePred24, CoreArithmeticNs226.u, Pi.one_apply] at core_arithmetic_eq_lem_15176 hi
      nlinarith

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
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hy.1).1).sub
    ((ConvexMeasureNs30.ConvexMeasureNs1540.tendsto_le_lem_56 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, tendsto_eventually_lem_46 S, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.MatrixLinearNs1638 Z α γ w (k + 1) (convexMeasureDef_14 k) a)

abbrev IsMatrixLinearLePred72 (S : ConvexMeasureNs30 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem combinatorics_graph_eq_lem_1390 {A : MatrixLinearNs110} (g : SchemesCurvesNs400) (y : A.M.F) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have e : ∀ z, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g z) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z := fun z => by
    rw [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
    conv_lhs => rw [← A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490 g]
    exact (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq _ _
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254]
  rw [ConvexMeasureNs210.convex_measure_eq_lem_6816, ← ConvexMeasureNs210.convex_measure_eq_lem_1200, e]

theorem core_arithmetic_prop_lem_42 (i : ℕ) : CoreArithmeticNs232 S.d (F.E i) (IsMatrixLinearLePred72 S a i) (S.d.D (F.hasDerivDef_8 i)) (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (F.hasDerivDef_8 i).matrix_linear_eq_lem_3254) where
  submoduleZmodDef_2 v := by simp [F.submoduleZmodDef_2, convexMeasureDef_14]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.convex_measure_eq_lem_2552 _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact combinatorics_graph_eq_lem_1390 _ _

theorem tendsto_eq_lem_26 (i : ℕ) : (F.E i).z 0 = F.hasDerivDef_8 i := by
  rw [F.z, F.combinatorics_graph_ne_zero_lem_238 0 (by simp [convexMeasureDef_14])]
  exact one_smul _ _

theorem tendsto_eq_lem_114 : Tendsto (fun i => logDef_2 S.c₀ (k + 1) (IsMatrixLinearLePred72 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.convex_measure_eq_lem_4866]
  exact tendsto_eq_lem_102 _ _ _ (core_arithmetic_eventually_lem S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem core_arithmetic_le_lem_4024 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (u i, 1))) :
    (CoreArithmeticNs226.fin u).depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * ((CoreArithmeticNs226.fin u).depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ (CoreArithmeticNs226.fin u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.fin u)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have key := core_arithmetic_prop_of_tendsto_lem_24 hy F.rep (tendsto_log_eq_lem_6 hu).1 (S.tendsto_eq_lem_308 (v := u) hu.2.1 hy F.rep) (tendsto_eq_lem_114 F) k (by
    filter_upwards [e, hu.1] with i matrixLinearDef_166 hi
    simpa only [matrixLinearDef_166, tendsto_eq_lem_26, CoreArithmeticNs226.u] using (core_arithmetic_prop_lem_42 F i).fin S.hA.val_fld_4950 hi)
  have one : (CoreArithmeticNs226.fin fun _ => 1).depth R = 0 := ConvexMeasureNs2052.artin_galois_eventually_lem_6 (by simp [CoreArithmeticNs226.u])
  rwa [S.witt_subspace_eq_lem_526 u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact ConvexMeasureNs2052.abs_eq_lem_138 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem core_arithmetic_le_lem_5420 {u : ℕ → ℕ} (hu : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (1, u i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) :
    (CoreArithmeticNs226.inf u).depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * ((CoreArithmeticNs226.inf u).depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ (CoreArithmeticNs226.inf u).depth R * (S.norm_iff_lem _).convexMeasureDef_398 x ((S.norm_iff_lem (.inf u)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [IsAbelianHeightsLePred24, CoreArithmeticNs226.u, max_eq_left (show 1 ≤ u i by simp only [CoreArithmeticNs226.u] at h2; omega)] using hi
  have statement_type_bridge : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [CoreArithmeticNs226.u] at hi; omega)
  have size := core_arithmetic_eventually_lem S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ((k + 1) * IsMatrixLinearLePred72 S a i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (F.hasDerivDef_8 i) (IsMatrixLinearLePred72 S a i) ∧
      (((k + 1) * IsMatrixLinearLePred72 S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (IsMatrixLinearLePred72 S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i matrixLinearDef_166 hi
    have hR : (F.E i).PolynomialRingsNs1248 = (k + 1) * IsMatrixLinearLePred72 S a i := by
      simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [tendsto_eq_lem_26, F.range] at hz
    refine ⟨hR ▸ matrixLinearDef_166.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := core_arithmetic_prop_of_tendsto_lem_24 hy F.rep (tendsto_log_eq_lem_6 hu).1 (S.tendsto_eq_lem_396 hac hc hy F.rep hρ) (tendsto_eq_lem_114 F) k (by
    filter_upwards [e, hu.1, statement_type_bridge] with i matrixLinearDef_166 hi hs
    simpa only [matrixLinearDef_166.1, hs, Nat.cast_one, div_one, tendsto_eq_lem_26, CoreArithmeticNs226.u] using (core_arithmetic_prop_lem_42 F i).convex_measure_prop_lem_8 S.hA.val_fld_4950 hi)
  have hξ : R.matrix_linear_le_lem_4 (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (CoreArithmeticNs226.inf u).depth R := by
    rw [one_mul]
    refine ConvexMeasureNs2052.artin_galois_eventually_lem_6 ((tendsto_log_eq_lem_6 hu).1.congr' (statement_type_bridge.mono fun i hi => ?_))
    simp [hi, CoreArithmeticNs226.u]
  rwa [S.witt_subspace_eq_of_log_lem hac hc u 1 x _ hu hξ, one_smul] at key

theorem core_arithmetic_le_lem_3308 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hy : S.CoreArithmeticNs42 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (𝔭.sumDef_10 i, den 𝔭 i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (F.E i).PolynomialRingsNs1248) :
    𝔭.depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.K Z w) * norm_integral_eq_of_measurable_lem x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  have base : 𝔭.depth R * norm_integral_eq_of_measurable_lem x ^ 2 - k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) + S.ht y -
      (k + 1) * S.ht F.hasDerivDef_8 ≤ 𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact core_arithmetic_le_lem_4024 F h hy (e.mono fun i hi => by simpa [CoreArithmeticNs226.sumDef_10, den] using hi.1)
    | inf u => exact core_arithmetic_le_lem_5420 F h hy (e.mono fun i hi => by simpa [CoreArithmeticNs226.sumDef_10, den] using hi)
  have d0 := (tendsto_log_eq_lem_6 h).2
  have n0 : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have hc : k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.convex_measure_le_lem_8 a (S.K Z w)) * norm_integral_eq_of_measurable_lem x) ≤ k * (𝔭.depth R * norm_integral_eq_of_measurable_lem (S.K Z w) * norm_integral_eq_of_measurable_lem x) := by
    gcongr
    exact S.convex_measure_le_lem_1958 a _
  have hz : (k + 1) * S.ht F.hasDerivDef_8 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.convex_measure_exists_lem_336 hy]

end PlacedTensorLiouville.Heights.CoreArithmeticNs2892
