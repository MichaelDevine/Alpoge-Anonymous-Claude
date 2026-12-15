module
public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638Part2
public import Proofs.CoreArithmetic.HeightsCoreArithmeticEventuallyPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart62
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44Part2
import Proofs.CoreArithmetic.HeightsTendstoLogEqPart2

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1304
theorem matrix_linear_eq_lem_10528 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} (hG : d.IsPadicValLogPrimeExistsPred C) {k : ℕ} (hk : 2 ≤ k)
    (E : MatrixLinearNs110.WittSubspaceNs624 A k) (off : E.MatrixLinearNs2764 (0, 1)) : ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
    (∀ s : Finset Nat.Primes, ∑ ℓ ∈ s, τ₀ ℓ * Real.log ℓ ≤
      ∑ v, d.D (E.z v) + C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ∧
    ∀ (ℓ : Nat.Primes) (z' : A.M.F) (ρ : ℕ), E.MatrixLinearNs2764 (primeDef (ℓ, 1)) → A.ConvexMeasureReductionNs2 z' → ConvexMeasureNs2026.ConvexMeasureNs836 z' ρ →
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (0, 1))).matrix_linear_eq_lem_3254 ^ 2 / k -
        dist z' ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1))) * CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef (0, 1))).matrix_linear_eq_lem_3254 -
        2 * ρ * τ₀ ℓ ≤
      (A.pl ℓ).b (E.convex_measure_eq_lem_120 (primeDef (ℓ, 1))) ((A.pl ℓ).nu_2 z') := by
  obtain ⟨τ₀, hτ, hsum, hb⟩ := hG E off; refine ⟨τ₀, hτ, hsum, fun ℓ z' ρ hoff hz hρ => ?_⟩
  have key := hb ℓ ℓ z' ρ (by exact_mod_cast ℓ.prop.ne_zero) (by simpa [primeDef] using hoff) hz hρ
  have hct := ConvexMeasureNs2026.matrix_linear_le_lem_368 A.mass E.toData2 hk 1 (by simp) (by simpa [primeDef] using off) k
    (by rw [NNReal.coe_natCast]; linarith) (by exact_mod_cast (by omega : k ≠ 0)) z' ρ hρ
  have hd := FilteredRingGrading.abs_le_lem_1176 (L := A.M.Sub Unit) A.mass z' ((k : ℝ≥0)⁻¹ • E.convex_measure_eq_lem_120 (primeDef (0, 1)))
  rw [FilteredRingGrading.abs_eq_lem_792] at hd
  simp only [padicValInt_self, primeDef, Int.cast_zero, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    one_smul, one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    neg_zero, NNReal.coe_natCast] at key hct hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hd (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (E.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254)]

variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416}
  {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {N : Fin k → ℤ} {a : ℝ≥0} (F : S.MatrixLinearNs1638 Z α γ w k N a)

theorem matrix_linear_prop_lem_318 {s : ℤ} (hs : ∀ v, s ≠ N v) (i : ℕ) : (F.E i).MatrixLinearNs2764 (primeDef (s, 1)) := by
  refine ⟨by simp [primeDef], fun v h => hs v ?_⟩
  simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, (F.E i).cast, F.submoduleZmodDef_2, primeDef, matrixMatrixDef_262] at h
  exact_mod_cast (by linarith : (s : ℚ) = N v)

theorem log_sum_eventually_lem_2 : ∀ᶠ i in (R.U : Filter ℕ), ∑ v, S.d.D ((F.E i).z v) +
    S.c₀ * (F.E i).PolynomialRingsNs1248 ^ 2 * Real.log (2 * (F.E i).H * (F.E i).PolynomialRingsNs1248) ≤ R.J i ^ 4 := by
  have matrix_eq_zero_lem_168 := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 2 < 3)).isBigO.comp_tendsto
    (ConvexMeasureNs2052.tendsto_abs_eventually_lem_2 (R := R))
  have rr := core_arithmetic_eventually_lem_2 (((CoreArithmeticNs1618.core_arithmetic_eq_lem_6424 (fun _ => by positivity)
    ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left ((2 * a : ℝ≥0) : ℝ)) 0).const_mul_left k))
  refine core_arithmetic_eventually_lem_8 ((IsBigO.fun_sum fun v _ => (tendsto_eq_lem_126 ?_).trans matrix_eq_zero_lem_168).add
    (.of_bound (|S.c₀| * (2 * F.H)) ?_))
  · simpa only [F.z] using (F.rep.matrix_linear_eq_lem_120 (F.g v)).1.1
  filter_upwards [rr, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hr matrix_eq_zero_lem_168
  have e : ((F.E i).PolynomialRingsNs1248 : ℝ) ≤ R.J i := by simpa [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.range] using hr
  have convexMeasureDef_642 := Real.log_natCast_nonneg (2 * (F.E i).H * (F.E i).PolynomialRingsNs1248); push_cast at convexMeasureDef_642
  have l1 : Real.log (2 * (F.E i).H * (F.E i).PolynomialRingsNs1248) ≤ 2 * F.H * R.J i := by
    rw [F.convex_measure_eq_lem_4866]; exact (Real.log_le_self (by positivity)).trans (by gcongr)
  rw [Function.comp_apply, norm_mul, norm_mul, Real.norm_of_nonneg convexMeasureDef_642, norm_pow, Real.norm_natCast,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) e 2)
    (abs_nonneg S.c₀)) l1 convexMeasureDef_642 (by positivity)]

theorem witt_subspace_eventually_lem_24 (hk : 2 ≤ k) (hN : ∀ v, N v < 0) {x₀ : S.X} {y₀ : ℕ → S.A.M.F}
    (hy₀ : S.CoreArithmeticNs42 y₀ x₀.1) (e₀ : ∀ᶠ i in (R.U : Filter ℕ), y₀ i = (F.E i).convex_measure_eq_lem_120 (primeDef (0, 1))) :
    R.ArtinGaloisNs1996 fun P => ∀ (x : S.X) (y : ℕ → S.A.M.F), S.CoreArithmeticNs42 y x.1 →
      (∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).convex_measure_eq_lem_120 (primeDef (P i, 1))) →
      norm_integral_eq_of_measurable_lem x₀ ^ 2 / k - dist (S.convex_measure_le_lem_8 a (S.K Z w)) ((k : ℝ≥0)⁻¹ • x₀) * norm_integral_eq_of_measurable_lem x₀ ≤
        (S.norm_iff_lem (.fin P)).convexMeasureDef_398 x ((S.norm_iff_lem (.fin P)).ν (S.convex_measure_le_lem_8 a (S.K Z w))) := by
  choose τ h_le_hyp_8702 h_mem_hyp_4058 h_eq_hyp_8288 using fun i => matrix_linear_eq_lem_10528 S.hA.convex_measure_eq_lem_1400 hk (F.E i)
    (by simpa [primeDef] using matrix_linear_prop_lem_318 F (fun v => (hN v).ne') i)
  have small := R.convex_measure_eventually_of_log_prime_lem τ (.of_forall h_le_hyp_8702) (by
    filter_upwards [log_sum_eventually_lem_2 F] with i hi s using (h_mem_hyp_4058 i s).trans hi)
  obtain ⟨ρ, hint, hρ⟩ := F.rep.1.range; obtain ⟨y', hy', -, sum_ne_zero_of_abs_lem, -⟩ := hy₀.smul (k : ℝ≥0)⁻¹
  have IsCombinatoricsGraphLePred60 := hy₀.tendsto_eq_lem_524.2.1
  have mvpoly_poly_tot_deg_le_lem_236 : Tendsto (fun i => dist (F.hasDerivDef_8 i) ((k : ℝ≥0)⁻¹ • y₀ i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist (S.convex_measure_le_lem_8 a (S.K Z w)).1 ((k : ℝ≥0)⁻¹ • x₀.1))) :=
    (F.rep.tendsto_eq_lem_554 hy').congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((dist_dist_dist_le_right _ _ _).trans (sum_ne_zero_of_abs_lem i)) (by simp))
    (tendsto_const_nhds.div_atTop (CoreArithmeticNs1618.tendsto_eventually_lem_44 S) :
      Tendsto (fun i => (2 : ℝ) / S.lam i) _ _))
  refine ((ConvexMeasureNs2052.prime_eventually_lem_6 small).core_arithmetic_eq_lem_264 ConvexMeasureNs2052.core_arithmetic_eq_lem_17078).mono
    fun P ⟨⟨ℓ, hℓ⟩, hP⟩ x y hy h_step_hyp_56252 => ?_
  have err : Tendsto (fun i => 2 * ρ i * τ i (ℓ i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by have := h_le_hyp_8702 i (ℓ i); positivity) ?_
      (tendsto_prime_eventually_lem S 2)
    filter_upwards [hℓ, core_arithmetic_eventually_lem_2 hρ, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi h_le_hyp_4602 matrix_eq_zero_lem_168
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : R.J i * (1 / R.J i ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; nlinarith
    nlinarith [h_le_hyp_8702 i (ℓ i), mul_le_mul h_le_hyp_4602 hi.2 (h_le_hyp_8702 i (ℓ i)) (by linarith)]
  have left := (((IsCombinatoricsGraphLePred60.pow 2).div_const (k : ℝ)).sub (mvpoly_poly_tot_deg_le_lem_236.mul IsCombinatoricsGraphLePred60)).sub err; rw [sub_zero] at left
  refine le_of_tendsto_of_tendsto left (tendsto_eq_lem_462 hP (hℓ.mono fun _ => And.left) hy F.rep) ?_
  filter_upwards [hℓ, h_step_hyp_56252, e₀] with i hi hyi he
  have := h_eq_hyp_8288 i (ℓ i) (F.hasDerivDef_8 i) (ρ i)
    (matrix_linear_prop_lem_318 F (fun v => by have := hN v; omega) i) (F.rep.1.fin i) (hint i)
  rw [← he] at this; rw [hyi, hi.1]
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)); ring

end PlacedTensorLiouville.Heights.CoreArithmeticNs1304
