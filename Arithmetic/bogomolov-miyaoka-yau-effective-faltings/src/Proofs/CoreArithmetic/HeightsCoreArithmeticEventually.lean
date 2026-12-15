module

public import Proofs.ConvexMeasure.HeightsMatrixLinear14
public import Proofs.CoreArithmetic.HeightsArtinGaloisNs1996
public import Proofs.ConvexMeasure.HeightsStepConvexMeasureExp
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.CoreArithmetic.HeightsPrimeIff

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
  filter_upwards [hC, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop C, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ n)] at hi
  rw [pow_succ']
  exact (le_abs_self _).trans (hi.trans (by gcongr))

theorem core_arithmetic_eventually_lem_2 (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := ((tendsto_rpow_atTop (y := 9 / 10) (by norm_num)).comp (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))).eventually_ge_atTop C
  filter_upwards [hC, matrix_linear_mem_of_mvpoly_poly_lem_134, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi h₁ h₂
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R.J i ^ (1 / 10 : ℝ))] at hi
  refine (le_abs_self _).trans (hi.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_))
  rw [Function.comp, ← Real.rpow_add (by linarith)]
  norm_num

theorem convex_measure_eventually_lem_66 : ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ R.J i := by
  filter_upwards [R.hU S.exp_le_lem_62, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)).trans_eq (Real.rpow_one _)

variable {S} in
theorem tendsto_eq_lem_126 {y} (h : S.ConvexMeasureNs1540 y) : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 2 := by
  refine h.height.trans (.of_bound' ?_)
  filter_upwards [convex_measure_eventually_lem_66 S, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), sq (R.J i)]
  gcongr

theorem tendsto_prime_eventually_lem (c : ℝ) : Tendsto (fun i => c / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (CoreArithmeticNs1618.tendsto_eventually_lem_44 S))

variable {S} {P : ℕ → ℕ} {ℓ : ℕ → Nat.Primes} {x z : S.X} {y y' : ℕ → S.A.M.F}

theorem tendsto_eq_lem_414 (hP : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.CoreArithmeticNs42 y x.1) {n}
    (hn : S.ConvexMeasureNs1742 P n) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) (n i (ℓ i)) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 ((S.norm_iff_lem (.fin P)).convexMeasureDef_398 x (S.IsConvexMeasureExistsPred2 P n))) := by
  refine ((S.convex_measure_eq_lem_6150 hP).tendsto_eq_fld_4 x y n hy hn).congr' (hℓ.mono fun i hi => ?_)
  have log : Real.log (ℓ i) ≠ 0 := (Real.log_pos (by exact_mod_cast (ℓ i).2.one_lt)).ne'
  simp only [hi, ConvexMeasureNs30.log_sum_mem_of_prime_lem_2, Finset.sum_singleton, mul_div_mul_left _ _ log]

theorem tendsto_eq_lem_462 (hP : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R) (hℓ : ∀ᶠ i in (R.U : Filter ℕ), P i = ℓ i) (hy : S.CoreArithmeticNs42 y x.1)
    (hy' : S.CoreArithmeticNs42 y' z.1) : Tendsto (fun i => (S.A.pl (ℓ i)).b (y i) ((S.A.pl (ℓ i)).nu_2 (y' i)) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 ((S.norm_iff_lem (.fin P)).convexMeasureDef_398 x ((S.norm_iff_lem (.fin P)).ν z))) := by
  obtain ⟨IsMvpolyPolyCardExistsPred10, e⟩ := (S.convex_measure_eq_lem_6150 hP).prop_fld_658 z y' hy'
  rw [e]
  refine (tendsto_eq_lem_414 hP hℓ hy IsMvpolyPolyCardExistsPred10).congr' (hℓ.mono fun i hi => ?_)
  simp only [hi, (ℓ i).2.factorization_self, Nat.cast_one, one_smul]

theorem core_arithmetic_eq_lem_5372 (x z : S.X) : R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.IsConvexMeasureLePred108 (.fin P) x z := by
  have hy := S.prime_eq_lem_232 x
  have hy' := S.prime_eq_lem_232 z
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨ρ', convex_measure_eq_lem_2568, h_le_hyp_10960⟩ := hy'.1.range
  have both : ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (S.rep x i) (ρ i + ρ' i + 1) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (S.rep z i) (ρ i + ρ' i + 1) :=
    fun i => ⟨(int i).mono (by omega), (convex_measure_eq_lem_2568 i).mono (by omega)⟩
  have small := ConvexMeasureNs30.convex_measure_eventually_lem_20 (S := S) (y := S.rep x) (y' := S.rep z) (ρ := fun i => ρ i + ρ' i + 1) (by
    filter_upwards [core_arithmetic_eventually_lem_2 ((hρ.add h_le_hyp_10960).add (CoreArithmeticNs1618.core_arithmetic_eq_lem_24686 R 1)), core_arithmetic_eventually_lem_8 (tendsto_eq_lem_126 hy.1),
      core_arithmetic_eventually_lem_8 (tendsto_eq_lem_126 hy'.1)] with i h₁ h₂ h₃
    exact ⟨hy.1.fin i, hy'.1.fin i, (both i).1, (both i).2, by omega, by exact_mod_cast h₁, h₂, h₃⟩)
  refine ((ConvexMeasureNs2052.prime_eventually_lem_6 small).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ p => ?_
  obtain ⟨n, hn, rfl⟩ := (S.convex_measure_eq_lem_6150 hP).surj p
  have eq := hℓ.mono fun _ => And.left
  have left := ((tendsto_eq_lem_414 hP eq hy hn).add (tendsto_eq_lem_414 hP eq hy' hn)).sub (tendsto_prime_eventually_lem S 1)
  rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_eq_lem_414 (x := x ⊞ z) hP eq (hy.box hy').1 hn) ?_
  filter_upwards [hℓ, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_eq_zero_lem_168
  have col := S.d.convex_measure_le_of_prime_lem_18 one_pos (hy.1.fin i) (hy'.1.fin i) (convex_measure_iff_lem_166.2 (both i).1)
    (convex_measure_iff_lem_166.2 (both i).2) (ℓ i) (n i (ℓ i)) (hn.1 i _)
  have one : 1 / R.J i ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ matrix_eq_zero_lem_168) (by positivity)
  rw [← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [hi.2.1]) (by positivity)

theorem core_arithmetic_eq_lem_614 {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} (IsConvexMeasureExistsPred82 : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z) :
    R.ArtinGaloisNs1996 fun P => S.matrixLinearDef_14.CoreArithmeticNs130 (.fin P) (Set.range (S.K Z)) := by
  obtain ⟨T, count, dense⟩ := TopologicalSpace.exists_countable_dense (σ × Fin R.n → ℝ≥0)
  have absSumDef_26 := ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_mem_lem_4 count fun a _ => ConvexMeasureNs2052.ArtinGaloisNs1996.core_arithmetic_mem_lem_4 count fun b _ =>
    core_arithmetic_eq_lem_5372 (S.K Z a) (S.K Z b)
  exact (absSumDef_26.core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨h, hP⟩ =>
    S.matrixLinearDef_14.convex_measure_prop_lem_124 hP IsConvexMeasureExistsPred82 (S.matrixLinearDef_14.convex_measure_prop_lem_566 hP IsConvexMeasureExistsPred82 dense h)

end CoreArithmeticNs1304
end PlacedTensorLiouville.Heights
