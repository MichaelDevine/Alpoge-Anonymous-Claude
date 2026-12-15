module
public import Proofs.ConvexMeasure.HeightsMatrixLinear14
public import Proofs.CoreArithmetic.HeightsArtinGaloisNs1996Part2
public import Proofs.ConvexMeasure.HeightsStepConvexMeasureExpPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.CoreArithmetic.HeightsPrimeIffPart2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace CoreArithmeticNs1304
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {f : ℕ → ℝ}

theorem core_arithmetic_eventually_lem_8 {n : ℕ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ n) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i ^ (n + 1) := by
  obtain ⟨C, hC⟩ := h.bound
  filter_upwards [hC, (R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop (max C 1)] with i hi matrix_eq_zero_lem_168
  have h0 : 0 ≤ R.J i := le_trans zero_le_one ((le_max_right _ _).trans matrix_eq_zero_lem_168)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n)] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ n := hi
    _ ≤ R.J i * R.J i ^ n := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans matrix_eq_zero_lem_168) (pow_nonneg h0 n)
    _ = R.J i ^ (n + 1) := by ring

theorem core_arithmetic_eventually_lem_2 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (R.matrix_eq_zero_lem_168.mono_left R.hU)).eventually_ge_atTop C
  filter_upwards [hC, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R, matrix_linear_mem_of_mvpoly_poly_lem_134] with i hi matrix_eq_zero_lem_168 hC'
  have hp : 0 ≤ R.J i ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hp] at hi
  calc f i ≤ ‖f i‖ := Real.le_norm_self _
    _ ≤ C * R.J i ^ (1 / 10 : ℝ) := hi
    _ ≤ R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right hC' hp
    _ = R.J i := by
      rw [← Real.rpow_add (by linarith)]
      norm_num

theorem convex_measure_eventually_lem_66 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.exp_le_lem_62, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2
    _ = R.J i ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    _ ≤ R.J i :=
      (Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)

variable {S} in
theorem tendsto_eq_lem_126 {y} (h : S.ConvexMeasureNs1540 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [convex_measure_eventually_lem_66 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith)), Real.norm_of_nonneg (sq_nonneg _), sq (R.J i)]
  exact mul_le_mul_of_nonneg_right hi (by linarith)

theorem tendsto_prime_eventually_lem (c : ℝ) :
    Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (CoreArithmeticNs1618.tendsto_eventually_lem_44 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_eq_lem_414 (hP : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.CoreArithmeticNs42 y x.1) {n}
    (hn : S.ConvexMeasureNs1742 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.norm_iff_lem (.fin P)).convexMeasureDef_398 x (S.IsConvexMeasureExistsPred2 P n))) := by
  refine ((S.convex_measure_eq_lem_6150 hP).tendsto_eq_fld_4 x y n hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  have diff_on_diff_exists_lem_8 : Real.log ((ℓ i : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, ConvexMeasureNs30.log_sum_mem_of_prime_lem_2, Finset.sum_singleton]
  exact mul_div_mul_left _ _ diff_on_diff_exists_lem_8

theorem tendsto_eq_lem_462 (hP : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.CoreArithmeticNs42 y x.1)
    (hy' : S.CoreArithmeticNs42 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).nu_2 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.norm_iff_lem (.fin P)).convexMeasureDef_398 x ((S.norm_iff_lem (.fin P)).ν z))) := by
  obtain ⟨hn, hν⟩ := (S.convex_measure_eq_lem_6150 hP).prop_fld_658 z y' hy'
  rw [hν]
  refine (tendsto_eq_lem_414 hP hℓ hy hn).congr' ?_
  filter_upwards [hℓ] with i hi
  simp only [hi, Nat.Prime.factorization_self (ℓ i).2, Nat.cast_one, one_smul]

private theorem convex_measure_exists_lem_244 {y y' : ℕ → S.A.M.F} (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := h.range
  obtain ⟨ρ', IsCombinatoricsGraphLtPred34, h_le_hyp_10960⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [core_arithmetic_eventually_lem_2 ((hρ.add h_le_hyp_10960).add (CoreArithmeticNs1618.core_arithmetic_eq_lem_24686 R 1)),
    core_arithmetic_eventually_lem_8 (tendsto_eq_lem_126 h), core_arithmetic_eventually_lem_8 (tendsto_eq_lem_126 h')] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (convexMeasureDef_462 i).mono (by omega), (IsCombinatoricsGraphLtPred34 i).mono (by omega), by omega,
    by exact_mod_cast hi, hD, hD'⟩

theorem core_arithmetic_eq_lem_5372 (x z : S.X) : R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.IsConvexMeasureLePred108 (.fin P) x z := by
  have hy := S.prime_eq_lem_232 x
  have hy' := S.prime_eq_lem_232 z
  have prod_prop_lem := (ConvexMeasureNs30.CoreArithmeticNs42.box hy hy').1
  obtain ⟨ρ, hρ⟩ := convex_measure_exists_lem_244 hy.1 hy'.1
  refine ((ConvexMeasureNs2052.prime_eventually_lem_6 (ConvexMeasureNs30.convex_measure_eventually_lem_20 hρ)).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ => ?_
  intro p
  obtain ⟨n, hn, rfl⟩ := (S.convex_measure_eq_lem_6150 hP).surj p
  have sum_ne_zero_of_abs_lem := hℓ.mono fun i hi => hi.1
  have lim := ((tendsto_eq_lem_414 hP sum_ne_zero_of_abs_lem hy hn).add (tendsto_eq_lem_414 hP sum_ne_zero_of_abs_lem hy' hn)).sub (tendsto_prime_eventually_lem S 1)
  rw [sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim (tendsto_eq_lem_414 (x := x ⊞ z) hP sum_ne_zero_of_abs_lem prod_prop_lem hn) ?_
  filter_upwards [hℓ, hρ, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi hr matrix_eq_zero_lem_168
  obtain ⟨-, hc, -⟩ := hi
  obtain ⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, ly, h_step_hyp_52312, -⟩ := hr
  have key := S.d.convex_measure_le_of_prime_lem_18 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 ly) (convex_measure_iff_lem_166.2 h_step_hyp_52312) (ℓ i)
    (n i (ℓ i)) (hn.1 i (ℓ i))
  have one := hc.trans (div_le_one_of_le₀ (one_le_pow₀ matrix_eq_zero_lem_168) (sq_nonneg _))
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem core_arithmetic_eq_lem_614 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z) :
    R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, h_mem_hyp_1064, h_step_hyp_26526⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have absDef_100 : R.ArtinGaloisNs1996 fun P => ∀ q ∈ T ×ˢ T, S.matrixLinearDef_14.IsConvexMeasureLePred108 (.fin P) (S.K Z q.1) (S.K Z q.2) :=
    ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_mem_lem_4 (h_mem_hyp_1064.prod h_mem_hyp_1064) fun q _ => core_arithmetic_eq_lem_5372 (S.K Z q.1) (S.K Z q.2)
  refine (absDef_100.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨h, hP⟩ => ?_
  exact ConvexMeasureNs1562.convex_measure_prop_lem_124 S.matrixLinearDef_14 hP IsConvexMeasureExistsPred82
    (ConvexMeasureNs1562.convex_measure_prop_lem_566 S.matrixLinearDef_14 hP IsConvexMeasureExistsPred82 h_step_hyp_26526 fun a ha b hb => h (a, b) ⟨ha, hb⟩)

end CoreArithmeticNs1304
end PlacedTensorLiouville.Heights
