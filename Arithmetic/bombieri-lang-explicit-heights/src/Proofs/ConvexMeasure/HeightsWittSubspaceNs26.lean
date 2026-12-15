module

public import Proofs.ConvexMeasure.HeightsAbsExists286
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs1618TendstoEventually44

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
abbrev WittSubspaceNs26 := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def MatrixLinearExpansionNs (w w' : S.WittSubspaceNs26) : Prop := (fun p => dist (w p) (w' p)) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.WittSubspaceNs26}

private theorem tendsto_eq_lem_282 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.primeDef_32 atTop := (CoreArithmeticNs1618.tendsto_eventually_lem_44 S).comp R.tendsto_eventually_lem_6
private theorem prime_eventually_lem_10 (c : ℝ) : (fun _ => c) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp tendsto_eq_lem_282))
private theorem convex_measure_prop_of_prime_lem_50 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.primeDef_32, dist (w p) (w' p) ≤ e p) : S.MatrixLinearExpansionNs w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem tendsto_eq_of_prime_lem {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.primeDef_32 (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.primeDef_32 (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem MatrixLinearExpansionNs.symm (h : S.MatrixLinearExpansionNs w w') : S.MatrixLinearExpansionNs w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem MatrixLinearExpansionNs.trans (h : S.MatrixLinearExpansionNs w w') (h' : S.MatrixLinearExpansionNs w' w'') : S.MatrixLinearExpansionNs w w'' :=
  convex_measure_prop_of_prime_lem_50 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem convex_measure_eq_lem_1100 (h : ∀ᶠ p in R.primeDef_32, w p = w' p) : S.MatrixLinearExpansionNs w w' :=
  convex_measure_prop_of_prime_lem_50 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem convex_measure_eq_lem_5120 {y} (h : S.CoreArithmeticNs42 y x.1) : S.PolynomialRingsNs6 x fun p => S.A.primeDef_126 p.2 (y p.1) :=
  ⟨y, h, convex_measure_eq_lem_1100 (.of_forall fun _ => rfl)⟩
private theorem PolynomialRingsNs6.convex_measure_eq_lem_7640 {y} (h : S.PolynomialRingsNs6 x w) (hy : S.CoreArithmeticNs42 y x.1) : S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := CoreArithmeticNs1618.core_arithmetic_eq_of_tendsto_lem_4 S (dist_self x.1 ▸ CoreArithmeticNs42.tendsto_eq_lem_554 hy hy')
  refine MatrixLinearExpansionNs.trans (convex_measure_prop_of_prime_lem_50 (close.comp_tendsto R.tendsto_eventually_lem_6) (.of_forall fun p => ?_)) e
  simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 p.2).dist_le_mul (y p.1) (y' p.1)
theorem PolynomialRingsNs6.sum_ne_zero_of_abs_lem (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 x w') : S.MatrixLinearExpansionNs w w' :=
  (h.convex_measure_eq_lem_7640 (S.prime_eq_lem_232 x)).symm.trans (h'.convex_measure_eq_lem_7640 (S.prime_eq_lem_232 x))
theorem PolynomialRingsNs6.congr (h : S.PolynomialRingsNs6 x w) (e : S.MatrixLinearExpansionNs w w') : S.PolynomialRingsNs6 x w' :=
  h.imp fun _ hy => ⟨hy.1, MatrixLinearExpansionNs.trans hy.2 e⟩

private theorem sum_le_lem_712 {y y' : S.A.M.F} {ρ : ℕ} (polynomial_rings_eq_lem_7266 : S.A.ConvexMeasureReductionNs2 y) (h_eq_hyp_1952 : S.A.ConvexMeasureReductionNs2 y') (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ)
    (hy' : ConvexMeasureNs2026.ConvexMeasureNs836 y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.suppSumDef P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have IsConvexMeasureLePred64 := convex_measure_iff_lem_166.2 hy
  have h_eq_hyp_8686 := convex_measure_iff_lem_166.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one polynomial_rings_eq_lem_7266 h_eq_hyp_1952 IsConvexMeasureLePred64 h_eq_hyp_8686
  have part := (S.d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 IsConvexMeasureLePred64 h_eq_hyp_8686).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have matrix_linear_le_lem_536 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [ConvexMeasureNs62.logPrimeSumDef_4, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952)]
theorem convex_measure_eventually_lem_20 {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.primeDef_32, S.A.suppSumDef p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.primeDef_126 p.2 (y p.1 ⊞₂ y' p.1)) (S.A.primeDef_126 p.2 (y p.1) ⊞₂ S.A.primeDef_126 p.2 (y' p.1)) ≤ 1 := by
  have top := R.matrix_eq_zero_lem_168.mono_left R.hU
  have small := R.convex_measure_eventually_of_log_prime_lem (fun i P => S.A.suppSumDef P (y i) (y' i))
    (.of_forall fun i P => MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := sum_le_lem_712 polynomial_rings_eq_lem_7266 h_eq_hyp_1952 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.tendsto_eventually_lem_6.eventually h, R.tendsto_eventually_lem_6.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, hy, hy', _, range, _⟩ matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.convex_measure_le_of_prime_lem_20 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 hy) (convex_measure_iff_lem_166.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact MatrixLinearNs110.matrix_linear_le_lem_1636 _ _ _
    _ = 1 := by field_simp

private theorem convex_measure_eventually_lem_154 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.matrix_eq_zero_lem_168.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi matrix_linear_mem_of_mvpoly_poly_lem_134 one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right matrix_linear_mem_of_mvpoly_poly_lem_134 pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem ConvexMeasureNs1540.polynomial_rings_le_lem {y} (h : S.ConvexMeasureNs1540 y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, convex_measure_eventually_lem_154 (CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S), convex_measure_eventually_lem_154 ((CoreArithmeticNs1618.core_arithmetic_le_lem_3606 S).const_mul_left C),
    CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem ConvexMeasureNs1540.convex_measure_exists_lem_244 {y y'} (h : S.ConvexMeasureNs1540 y) (h' : S.ConvexMeasureNs1540 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ S.A.ConvexMeasureReductionNs2 (y' i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (ρ i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := h.range
  obtain ⟨ρ', IsCombinatoricsGraphLtPred34, h_le_hyp_10960⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [convex_measure_eventually_lem_154 ((hρ.add h_le_hyp_10960).add (CoreArithmeticNs1618.core_arithmetic_eq_lem_24686 R 1)), h.polynomial_rings_le_lem, h'.polynomial_rings_le_lem] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (convexMeasureDef_462 i).mono (by omega), (IsCombinatoricsGraphLtPred34 i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem PolynomialRingsNs6.box (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') : S.PolynomialRingsNs6 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := ConvexMeasureNs1540.convex_measure_exists_lem_244 hy.1 hy'.1
  refine ⟨_, (CoreArithmeticNs42.box hy hy').1, convex_measure_prop_of_prime_lem_50 ((prime_eventually_lem_10 1).add (e.add e')) ?_⟩
  exact (convex_measure_eventually_lem_20 hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (convex_measure_eq_lem_7224 _ _ _ _))
theorem PolynomialRingsNs6.smul (h : S.PolynomialRingsNs6 x w) (t : ℝ≥0) : S.PolynomialRingsNs6 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := CoreArithmeticNs42.smul hy t
  refine ⟨y', hy', convex_measure_prop_of_prime_lem_50 ((prime_eventually_lem_10 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (MatrixLinearNs110.convex_measure_le_lem_2554 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, MatrixLinearNs110.convex_measure_eq_lem_6320] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (CoreArithmeticNs3666.convex_measure_eq_zero_lem t _ _).le)
theorem PolynomialRingsNs6.matrix_linear_eq_lem_120 (h : S.PolynomialRingsNs6 x w) (g : ProjectiveVarieties) : S.PolynomialRingsNs6 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (CoreArithmeticNs42.matrix_linear_eq_lem_120 hy g).1, e.congr_left fun p => ?_⟩
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, MatrixLinearNs110.convex_measure_eq_lem_7158]
  exact (((S.A.res p.2).convex_measure_eq_lem_2734 (g p.1)).dist_eq _ _).symm
theorem core_arithmetic_eq_zero_lem_196 : S.PolynomialRingsNs6 0 fun _ => 0 :=
  (convex_measure_eq_lem_5120 (x := 0) combinatorics_graph_eventually_lem_28).congr (convex_measure_eq_lem_1100 (.of_forall fun p =>
    convex_measure_iff_lem_82.1 ((MatrixLinearNs110.convex_measure_eq_lem_3584 p.2 0).trans convex_measure_iff_lem_362)))

private theorem CoreArithmeticNs42.tendsto_eq_lem_360 {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) : Tendsto (fun p =>
    CoreArithmeticNs3666.tensorLiouvilleDef_126 (S.A.primeDef_126 p.2 (y p.1)) (S.A.primeDef_126 p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 (tensorLiouvilleDef_126 x z)) := by
  obtain ⟨ρ, hρ⟩ := ConvexMeasureNs1540.convex_measure_exists_lem_244 h.1 h'.1
  have low := (CoreArithmeticNs42.tendsto_eq_lem_540 h h').comp R.tendsto_eventually_lem_6
  have top := (tendsto_pow_atTop two_ne_zero).comp (tendsto_eq_lem_282 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (MatrixLinearNs110.convex_measure_le_lem_922 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [convex_measure_eventually_lem_20 hρ, R.tendsto_eventually_lem_6.eventually hρ, R.tendsto_eventually_lem_6.eventually (CoreArithmeticNs1618.core_arithmetic_eventually_lem_60 R)]
    with p hp ⟨polynomial_rings_eq_lem_7266, h_eq_hyp_1952, hy, hy', _, range, _⟩ one
  have gp := (S.d.convex_measure_le_of_prime_lem_20 one_pos polynomial_rings_eq_lem_7266 h_eq_hyp_1952 (convex_measure_iff_lem_166.2 hy) (convex_measure_iff_lem_166.2 hy') p.2).2
  have small : ρ p.1 * S.A.suppSumDef p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (MatrixLinearNs110.matrix_linear_le_lem_1636 _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem CoreArithmeticNs42.tendsto_eq_lem_614 {y} (h : S.CoreArithmeticNs42 y x.1) :
    Tendsto (fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.A.primeDef_126 p.2 (y p.1)) / S.lam p.1) R.primeDef_32 (𝓝 (norm_integral_eq_of_measurable_lem x)) :=
  ((CoreArithmeticNs42.tendsto_eq_lem_524 h).1.comp R.tendsto_eventually_lem_6).congr fun p => by rw [MatrixLinearNs110.convex_measure_eq_lem_3584]; rfl
private theorem CoreArithmeticNs42.tendsto_eq_lem_566 {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) : Tendsto (fun p =>
    dist (S.A.primeDef_126 p.2 (y p.1)) (S.A.primeDef_126 p.2 (y' p.1)) / S.lam p.1) R.primeDef_32 (𝓝 (dist x z)) := by
  have sq := (((h.tendsto_eq_lem_614.pow 2).add (h'.tendsto_eq_lem_614.pow 2)).sub
    ((h.tendsto_eq_lem_360 h').const_mul 2)).sqrt
  rw [ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ConvexMeasureNs1358.finrank_abs_zmod_eq_lem, ← ConvexMeasureNs1358.integral_eq_lem_174, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), abs_le_lem_16]
  congr 1
  ring

theorem PolynomialRingsNs6.tendsto_eq_lem_554 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.primeDef_32 (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact tendsto_eq_of_prime_lem (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (CoreArithmeticNs42.tendsto_eq_lem_566 hy hy')
theorem PolynomialRingsNs6.tendsto_eq_lem_524 (h : S.PolynomialRingsNs6 x w) : Tendsto (fun p => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (w p) / S.lam p.1) R.primeDef_32 (𝓝 (norm_integral_eq_of_measurable_lem x)) :=
  h.tendsto_eq_lem_554 core_arithmetic_eq_zero_lem_196
theorem PolynomialRingsNs6.tendsto_eq_lem_540 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w') :
    Tendsto (fun p => CoreArithmeticNs3666.tensorLiouvilleDef_126 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.primeDef_32 (𝓝 (tensorLiouvilleDef_126 x z)) := by
  rw [ConvexMeasureNs1358.integral_eq_lem_164]
  refine ((((h.tendsto_eq_lem_524.pow 2).add (h'.tendsto_eq_lem_524.pow 2)).sub ((h.tendsto_eq_lem_554 h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [CoreArithmeticNs3666.tensorLiouvilleDef_126]
  ring
theorem PolynomialRingsNs6.convex_measure_mem_lem_14 (h : S.PolynomialRingsNs6 x w) (h' : S.PolynomialRingsNs6 z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.tendsto_eq_lem_554 h') (by simp))
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
