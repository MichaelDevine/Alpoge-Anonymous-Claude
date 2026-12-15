module

public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638
public import Proofs.CoreArithmetic.HeightsCoreArithmeticEventually
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart31
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44
import Proofs.CoreArithmetic.HeightsTendstoLogEq

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
namespace CoreArithmeticNs1304

theorem matrix_linear_eq_lem_10528 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} (hG : d.IsPadicValLogPrimeExistsPred C) {k : ℕ} (hk : 2 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k)
    (off : E.MatrixLinearNs2764 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.MatrixLinearNs2764 (primeDef (ℓ, 1)) → A.ConvexMeasureReductionNs2 z' → ConvexMeasureNs2026.ConvexMeasureNs836 z' ρ →
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (0, 1))).matrix_linear_eq_lem_3254 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (0, 1))).matrix_linear_eq_lem_3254 - 2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.convex_measure_eq_lem_120 (primeDef (ℓ, 1))) ((A.pl ℓ).nu_2 z') := by
  obtain ⟨τ₀, nonneg, sum, law⟩ := hG E off
  refine ⟨τ₀, nonneg, sum, fun ℓ z' ρ h_step_hyp_31804 fin int => ?_⟩
  simp only [primeDef, Int.cast_zero, Int.cast_one] at h_step_hyp_31804 ⊢
  have G := law ℓ ℓ z' ρ (by exact_mod_cast ℓ.2.ne_zero) h_step_hyp_31804 fin int
  have matrix_linear_le_lem_368 := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass E.toData2 hk 1 (by simp) (by simpa using off) k (by simp) (by positivity) z' ρ int
  have short := FilteredRingGrading.abs_le_lem_1176 (A.pl ℓ).convex_measure_eq_lem_1214 z' ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (0, 1))
  rw [FilteredRingGrading.abs_eq_lem_792] at short
  rw [padicValInt.self ℓ.2.one_lt, Nat.cast_one, Nat.cast_one, one_mul, one_smul] at G
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at matrix_linear_le_lem_368
  linarith [mul_le_mul_of_nonneg_right short (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254)]

variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.MatrixLinearNs1638 Z α γ w k N a)

theorem matrix_linear_prop_lem_318 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).MatrixLinearNs2764 (primeDef (s, 1)) := by
  refine ⟨fun e => by simpa [primeDef] using congrArg Prod.snd e, fun v => ?_⟩
  have : (F.E i).matrix_linear_prop_of_mvpoly_poly_lem_16 v (primeDef (s, 1)) = (s - N v : ℤ) := by
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, (F.E i).cast, F.submoduleZmodDef_2, matrixMatrixDef_262, primeDef, sub_eq_add_neg]
  rw [this]
  exact_mod_cast sub_ne_zero.2 (hs v)

theorem log_sum_eventually_lem_2 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).PolynomialRingsNs1248 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).PolynomialRingsNs1248) ≤ R.J i ^ 4 := by
  have up : (fun i => R.J i ^ 2) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    ((isLittleO_pow_pow_atTop_of_lt (by norm_num)).comp_tendsto ConvexMeasureNs2052.tendsto_abs_eventually_lem_2).isBigO
  have height : (fun i => ∑ v, S.d.D ((F.E i).z v)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ 3 :=
    IsBigO.fun_sum fun v _ => ((tendsto_eq_lem_126 F.rep.1).trans up).congr_left fun i => by
      rw [F.z]
      exact (S.d.convex_measure_eq_lem_2552 _ (F.rep.1.fin i)).symm
  have range : (fun i => ((F.E i).PolynomialRingsNs1248 : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
    have one := CoreArithmeticNs1618.core_arithmetic_eq_lem_6424 (f := fun i => ((2 * a : ℝ≥0) : ℝ) * S.lam i) (fun i => by positivity)
      ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left _) 0
    refine .of_bound' ((core_arithmetic_eventually_lem_2 (one.const_mul_left k)).mono fun i hi => ?_)
    rw [Real.norm_natCast]
    refine le_trans (le_of_eq ?_) (hi.trans (le_abs_self _))
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range]
  have log : (fun i => Real.log (2 * (F.E i).H * (F.E i).PolynomialRingsNs1248)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) (range.const_mul_left (2 * F.H))
    have cast : (2 * F.H * (F.E i).PolynomialRingsNs1248 : ℝ) = (2 * F.H * (F.E i).PolynomialRingsNs1248 : ℕ) := by norm_cast
    rw [F.convex_measure_eq_lem_4866, cast, Real.norm_natCast, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)
  refine core_arithmetic_eventually_lem_8 (height.add ?_)
  simpa only [mul_assoc, ← pow_succ] using ((range.pow 2).mul log).const_mul_left S.c₀

theorem witt_subspace_eventually_lem_24 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F} (hy₀ : S.CoreArithmeticNs42 y₀ x₀.1)
    (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).convex_measure_eq_lem_120 (primeDef (0, 1))) : R.ArtinGaloisNs1996 fun P =>
    ∀ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 → (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (P i, 1))) →
      norm_integral_eq_of_measurable_lem x₀ ^ 2 / k - dist (S.convex_measure_le_lem_8 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * norm_integral_eq_of_measurable_lem x₀ ≤
        (S.norm_iff_lem (.fin P)).convexMeasureDef_398 x ((S.norm_iff_lem (.fin P)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  choose τ₀ nonneg sum law using fun i =>
    matrix_linear_eq_lem_10528 S.hA.convex_measure_eq_lem_1400 hk (F.E i) (by simpa [primeDef] using matrix_linear_prop_lem_318 F (fun v => (hN v).ne') i)
  have small := R.convex_measure_eventually_of_log_prime_lem τ₀ (.of_forall nonneg) ((log_sum_eventually_lem_2 F).mono fun i hi s => (sum i s).trans hi)
  refine ((ConvexMeasureNs2052.prime_eventually_lem_6 small).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy e => ?_
  obtain ⟨ρ, int, hρ⟩ := F.rep.1.range
  obtain ⟨y', hy', -, sum_ne_zero_of_abs_lem, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have norm : Tendsto _ _ (𝓝 (norm_integral_eq_of_measurable_lem x₀)) := hy₀.tendsto_eq_lem_524.2.1
  have abelian_heights_eq_lem_3072 := (ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_296 (z := (k : ℝ≥0)⁻¹ • x₀) F.rep hy').add
    (tendsto_const_nhds (x := (2 : ℝ)).div_atTop (CoreArithmeticNs1618.tendsto_eventually_lem_44 S))
  have left := (((norm.pow 2).div_const k).sub (abelian_heights_eq_lem_3072.mul norm)).sub (tendsto_prime_eventually_lem S 2)
  rw [add_zero, sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_eq_lem_462 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, e, e₀, core_arithmetic_eventually_lem_2 hρ, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i ⟨eq, hτ⟩ e e₀ h₁ matrix_eq_zero_lem_168
  have main := law i (ℓ i) (F.hasDerivDef_8 i) (ρ i) (matrix_linear_prop_lem_318 F (fun v => by linarith [hN v, (ℓ i : ℕ).cast_nonneg (α := ℤ)]) i)
    (F.rep.1.fin i) (int i)
  rw [← eq, ← e, ← e₀] at main
  have err : ρ i * τ₀ i (ℓ i) ≤ 1 := by
    refine (mul_le_mul h₁ hτ (nonneg i _) (by linarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_self_pow₀ matrix_eq_zero_lem_168 two_ne_zero
  have det_eq_lem_342 := mul_le_mul_of_nonneg_right ((dist_triangle (F.hasDerivDef_8 i) (y' i) _).trans (add_le_add le_rfl (sum_ne_zero_of_abs_lem i)))
    (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (y₀ i).matrix_linear_eq_lem_3254)
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right (a := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y₀ i).matrix_linear_eq_lem_3254 ^ 2 / k -
    (dist (F.hasDerivDef_8 i) (y' i) + 2) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y₀ i).matrix_linear_eq_lem_3254 - 2) (by linarith) (by positivity))
  ring

end CoreArithmeticNs1304
end PlacedTensorLiouville.Heights
