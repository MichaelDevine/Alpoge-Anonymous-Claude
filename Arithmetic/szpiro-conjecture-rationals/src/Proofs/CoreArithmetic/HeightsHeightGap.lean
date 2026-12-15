module

public import Proofs.WittSubspace.HeightsMatrixLinearEq

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace CoreArithmeticNs1304
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def HeightGap (R : ConvexMeasureNs2052) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem HeightGap.exp_eventually_lem_18 {w w' : ℕ → ℝ} (h : HeightGap R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi hu matrix_eq_zero_lem_168
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ matrix_eq_zero_lem_168 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem HeightGap.log_eventually_lem_6 {w w' : ℕ → ℝ} (h : HeightGap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have matrix_eq_zero_lem_168 := ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := matrix_eq_zero_lem_168.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.exp_eventually_lem_18 one, matrix_eq_zero_lem_168] with i hi matrix_eq_zero_lem_168
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem HeightGap.core_arithmetic_prop_lem_3572 (h : HeightGap R (z α) (z γ)) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : R.ConvexMeasureNs40 (Z α + IsAbelianHeightsLePred24 P • Z γ) (z α) := by
  refine IsConvexMeasureExistsPred82.convex_measure_prop_of_exp_abs_lem_8 coeff_ne_zero_of_val_lem (h.exp_eventually_lem_18 ?_)
  filter_upwards [hP, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.matrix_linear_mem_lem_464 hi matrix_eq_zero_lem_168).2.2.2

def tendstoDef (S : ConvexMeasureNs30 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.convex_measure_le_lem_8 a z₀) + √(2 * m / k)

theorem tendsto_eq_lem_114 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => tendstoDef S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendsto_eq_lem_298 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [tendstoDef, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem core_arithmetic_le_lem_6500 (hn : 0 < R.n) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (abelian_heights_eq_lem_3072 : HeightGap R (z α) (z γ))
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.ArtinGaloisNs1996 fun P =>
    norm_integral_eq_of_measurable_lem (S.K Z w) ^ 2 - 6 * tendstoDef S (S.K Z w) (mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)) k a *
      norm_integral_eq_of_measurable_lem (S.K Z w) ≤
    S.matrixLinearDef_14.convexMeasureDef_398 (.fin P) (S.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 P • Z γ)) w) (S.matrixLinearDef_14.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.matrix_linear_nonempty_of_log_inj_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072.log_eventually_lem_6 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, convex_measure_le_lem_3234⟩ := S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem pos inj hw 0 1 (ConvexMeasureNs2052.abs_eq_lem_138 0)
    (ConvexMeasureNs2052.abs_eq_lem_138 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at convex_measure_le_lem_3234
  refine ((witt_subspace_eventually_lem_24 F hk neg hy₀ (e₀.mono fun _ => And.left)).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).mono
    fun P ⟨convex_measure_eq_lem_1400, coreArithmeticDef_804⟩ => ?_
  have hP := ConvexMeasureNs2052.core_arithmetic_eq_lem_7640 coreArithmeticDef_804
  have size := abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem coreArithmeticDef_804
  obtain ⟨x, y, hy, e, -, -, sum_ne_zero_of_abs_lem⟩ := S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem pos inj hw (IsAbelianHeightsLePred24 P) 1 hP.2.1 (ConvexMeasureNs2052.abs_eq_lem_138 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at sum_ne_zero_of_abs_lem
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.matrixLinearDef_14.convex_measure_le_lem_1094 hP (S.matrixLinearDef_14.abs_exists_lem_384 lin_indep_exists_lem (lin_indep_exists_lem.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem ⟨_, size⟩) w) ?_ convex_measure_le_lem_3234 sum_ne_zero_of_abs_lem
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.convex_measure_le_lem_1958 a _) ?_
  · rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.matrixLinearDef_14.convex_measure_eq_lem_1024 _ _ _ _ hP, ConvexMeasureNs1358.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (convex_measure_eq_lem_1400 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem core_arithmetic_eq_lem_23910 (hn : 0 < R.n) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (abelian_heights_eq_lem_3072 : HeightGap R (z α) (z γ)) :
    R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.IsConvexMeasureExistsPred62 (.fin P) (IsAbelianHeightsLePred24 P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)}
  have absSumDef_26 := ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_mem_lem_4 count fun w hw => ConvexMeasureNs2052.ArtinGaloisNs1996.all fun j : ℕ =>
    core_arithmetic_le_lem_6500 (S := S) hn IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072 (sub hw) (Nat.le_add_left 2 j) j
  refine (absSumDef_26.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).mono fun P ⟨h, coreArithmeticDef_804⟩ => ?_
  have hP := ConvexMeasureNs2052.core_arithmetic_eq_lem_7640 coreArithmeticDef_804
  have size := abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem coreArithmeticDef_804
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  refine S.matrixLinearDef_14.convex_measure_prop_of_abs_lem_26 hP lin_indep_exists_lem coeff_ne_zero_of_val_lem ⟨_, size⟩ dense fun w hw => ?_
  refine S.matrixLinearDef_14.convex_measure_eq_lem_1870 hP (S.matrixLinearDef_14.abs_exists_lem_384 lin_indep_exists_lem (lin_indep_exists_lem.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendsto_eq_lem_114 (S.K Z w) _).const_mul 6).mul_const (norm_integral_eq_of_measurable_lem (S.K Z w))).const_sub (norm_integral_eq_of_measurable_lem (S.K Z w) ^ 2)

end CoreArithmeticNs1304
end PlacedTensorLiouville.Heights
