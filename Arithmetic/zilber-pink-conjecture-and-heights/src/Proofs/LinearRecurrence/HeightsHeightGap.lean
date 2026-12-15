module
public import Proofs.WittSubspace.CoreArithmeticNs1304MatrixLinearEq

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
  filter_upwards [h, hu, (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop 1] with i hi hui matrix_eq_zero_lem_168
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem HeightGap.log_eventually_lem_6 {w w' : ℕ → ℝ} (h : HeightGap R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem HeightGap.core_arithmetic_prop_lem_3572 (h : HeightGap R (z α) (z γ)) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : R.ConvexMeasureNs40 (Z α + IsAbelianHeightsLePred24 P • Z γ) (z α) := by
  refine IsConvexMeasureExistsPred82.convex_measure_prop_of_exp_abs_lem_8 coeff_ne_zero_of_val_lem ((h.exp_eventually_lem_18 (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [ConvexMeasureNs2052.coreArithmeticDef_804, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [ConvexMeasureNs2052.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def tendstoDef (S : ConvexMeasureNs30 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.convex_measure_le_lem_8 a z₀) + √(2 * m / k)

theorem tendsto_eq_lem_114 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => tendstoDef S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.tendsto_eq_lem_298 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [tendstoDef, dist_comm z₀, Function.comp_def] using clip.add root

theorem core_arithmetic_le_lem_6500 (hn : 0 < R.n) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (abelian_heights_eq_lem_3072 : HeightGap R (z α) (z γ))
    (hw : IsConvexMeasureLePred8 (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.ArtinGaloisNs1996 fun P =>
    norm_integral_eq_of_measurable_lem (S.K Z w) ^ 2 - 6 * tendstoDef S (S.K Z w) (mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)) k a *
      norm_integral_eq_of_measurable_lem (S.K Z w) ≤
    S.matrixLinearDef_14.convexMeasureDef_398 (.fin P) (S.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 P • Z γ)) w) (S.matrixLinearDef_14.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.matrix_linear_nonempty_of_log_inj_lem IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072.log_eventually_lem_6 w hN a
  have matrix_linear_exists_lem_532 : R.ConvexMeasureNs88 1 := ⟨0, .of_forall fun i => by simp⟩
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  have e0 : (1 : convexMeasureDef_58) • Z α + (0 : convexMeasureDef_58) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, val_fld_2600, h_step_hyp_10382, -, h_step_hyp_16990, convex_measure_le_lem_3234⟩ := S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ matrix_linear_exists_lem_532
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 α⟩)
  rw [e0, Function.update_eq_self] at convex_measure_le_lem_3234
  have con := witt_subspace_eventually_lem_24 F hk neg val_fld_2600 (h_step_hyp_10382.mono fun i hi => hi.1)
  refine ((con.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨⟨hc, h_le_hyp_860⟩, h_step_hyp_7150⟩ => ?_
  have coreArithmeticDef_660 : (1 : convexMeasureDef_58) • Z α + IsAbelianHeightsLePred24 P • Z γ = Z α + IsAbelianHeightsLePred24 P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, sum_ne_zero_of_abs_lem⟩ := S.matrix_linear_prop_of_coprime_inj_lem hn F IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem (by omega) hN hw (IsAbelianHeightsLePred24 P) 1 h_step_hyp_7150.2.1 matrix_linear_exists_lem_532
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, IsAbelianHeightsLePred24]; omega⟩)
    (by rw [coreArithmeticDef_660]; exact ⟨_, abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h_le_hyp_860⟩)
  rw [coreArithmeticDef_660] at sum_ne_zero_of_abs_lem
  have hx : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • x₀) ≤ norm_integral_eq_of_measurable_lem (S.K Z w) := by
    rw [ConvexMeasureNs1358.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h_step_hyp_16990
  refine S.matrixLinearDef_14.convex_measure_le_lem_1094 h_step_hyp_7150 (S.matrixLinearDef_14.abs_exists_lem_384 lin_indep_exists_lem (lin_indep_exists_lem.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem ⟨_, abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h_le_hyp_860⟩) w) hx convex_measure_le_lem_3234
    sum_ne_zero_of_abs_lem (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.convex_measure_le_lem_1958 a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.matrixLinearDef_14.convex_measure_eq_lem_1024 _ _ _ _ h_step_hyp_7150, ConvexMeasureNs1358.convex_measure_eq_lem_6884, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem core_arithmetic_eq_lem_23910 (hn : 0 < R.n) (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (coeff_ne_zero_of_val_lem : α ≠ γ) (abelian_heights_eq_lem_3072 : HeightGap R (z α) (z γ)) :
    R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.IsConvexMeasureExistsPred62 (.fin P) (IsAbelianHeightsLePred24 P) Z α γ := by
  obtain ⟨T, hTs, h_mem_hyp_1064, h_closed_hyp_58⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | IsConvexMeasureLePred8 (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have artin_galois_eq_lem_548 := ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_mem_lem_4 h_mem_hyp_1064 fun a ha => ConvexMeasureNs2052.ArtinGaloisNs1996.all fun j : ℕ =>
    core_arithmetic_le_lem_6500 (S := S) (w := a) hn IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem abelian_heights_eq_lem_3072 (hTs ha) (k := j + 2) (by omega) j
  refine ((artin_galois_eq_lem_548.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eventually_lem_30).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨⟨hb, h_le_hyp_860⟩, h_step_hyp_7150⟩ => ?_
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  have hs : ∃ y, R.ConvexMeasureNs40 (Z α + IsAbelianHeightsLePred24 P • Z γ) y := ⟨_, abelian_heights_eq_lem_3072.core_arithmetic_prop_lem_3572 IsConvexMeasureExistsPred82 coeff_ne_zero_of_val_lem h_le_hyp_860⟩
  refine S.matrixLinearDef_14.convex_measure_prop_of_abs_lem_26 h_step_hyp_7150 lin_indep_exists_lem coeff_ne_zero_of_val_lem hs h_closed_hyp_58 fun a ha => ?_
  have lim := tendsto_const_nhds (x := norm_integral_eq_of_measurable_lem (S.K Z a) ^ 2).sub
    (((tendsto_eq_lem_114 (S := S) (S.K Z a)
      (mass_2 R.n S.κ (fun j => a (α, j)) - mass_2 R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (norm_integral_eq_of_measurable_lem (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.matrixLinearDef_14.prop_fld_1284 (.fin P) (S.K (Function.update Z α (Z α + IsAbelianHeightsLePred24 P • Z γ)) a) (S.matrixLinearDef_14.ν (.fin P) (S.K Z a)) h_step_hyp_7150
  rw [S.matrixLinearDef_14.prop_fld_1890 _ _ h_step_hyp_7150, S.matrixLinearDef_14.abs_exists_lem_384 lin_indep_exists_lem (lin_indep_exists_lem.convex_measure_prop_lem_22 coeff_ne_zero_of_val_lem hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end CoreArithmeticNs1304
end PlacedTensorLiouville.Heights
