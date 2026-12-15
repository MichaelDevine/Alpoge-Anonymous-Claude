module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart93
import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticLePart4
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1348
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA artinGaloisDef_970 : κ → ℕ} {S : κ → WittSubspaceNs8 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)}
  {V : ∀ α, towerBound → Θ α} {Ps : Finset (CoreArithmeticNs226 L)}

open Classical in
theorem core_arithmetic_le_lem_4212 : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA artinGaloisDef_970 : κ → ℕ) (S : κ → WittSubspaceNs8 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (fun τ' => (artinGaloisDef_316 σ (g.convexMeasureDef_346 (iA α) (artinGaloisDef_970 α)) (S α) τ').convex_measure_eq_lem_2594))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (V : ∀ α, towerBound → Θ α) (Ps : Finset (CoreArithmeticNs226 L)) (s : κ → CoreArithmeticNs226 L → ℝ),
      ArtinGaloisNs1908 w c sc g σ iA artinGaloisDef_970 S q X V Ps s →
    ∀ U : ArtinGaloisStruct158 w c c₂ cF sc g σ iA artinGaloisDef_970 S q J X V Ps, letI := U.lv.prop_fld_1292; ∀ p (hp : p ∈ Ps),
      sc.T * √(2 * ((sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
          2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274))) +
          U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) ≤
        sc.T ^ (-10 : ℤ) := by
  intro c₂ cF hc₂
  obtain ⟨c₀, hc₀⟩ := artin_galois_le_lem_90 (L := L) c₂ cF hc₂
  refine ⟨c₀, fun c hc w sc g σ κ _ _ iA artinGaloisDef_970 S q _ J Θ _ _ _ X V Ps s H U p hp => ?_⟩
  letI := U.lv.prop_fld_1292
  have hN2 := hc₀ c hc w sc g σ κ iA artinGaloisDef_970 S q J Θ X V Ps s H U
  have val_fld_6406 : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  set T := sc.T with h_step_hyp_60652
  set N := norm_integral_eq_of_measurable_lem (w.primeDef_126 p (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274)) with h_step_hyp_57466
  set k : ℝ := (Fintype.card κ : ℝ) with h_step_hyp_5224
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < T := by linarith
  have hk : k ≤ T := H.card
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by positivity
  have hn : (sc.n : ℝ) ≤ T := sc.combinatorics_graph_le_lem_3096
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by positivity
  have hNe : N = norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) := (AnalyticZeroFree.Field.ConvexMeasureReductionNs.convex_measure_eq_lem_1674 (h := w.toConvexMeasureReductionNs) p _).2
  have val_fld_4070 : 0 ≤ N := by rw [hNe]; exact dist_nonneg
  have hN : N ≤ T ^ 3 := by
    rw [hNe]
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) := dist_nonneg
    by_contra hlt
    push_neg at hlt
    have : (T ^ 3) ^ 2 < norm_integral_eq_of_measurable_lem (U.lv.Λ.IsConvexMeasureExistsPred2 U.lv.prop_fld_274) ^ 2 := by
      have h3 : 0 ≤ T ^ 3 := by positivity
      nlinarith
    have core_arithmetic_eq_lem_23628 : (T ^ 3) ^ 2 = T ^ 6 := by ring
    linarith
  set a : ℝ := T⁻¹ with h_step_hyp_44200
  have ha0 : 0 < a := inv_pos.mpr val_fld_2864
  have h_step_hyp_35408 : T * a = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have polynomial_rings_lt_lem_106 : a ≤ 1 / 100 := by
    rw [h_step_hyp_44200, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_13692
  have h_le_hyp_6916 : a ≤ 1 := by linarith
  have hz : ∀ m : ℕ, (T ^ 30) ^ (-(m : ℤ)) = a ^ (30 * m) := by
    intro m
    rw [zpow_neg, zpow_natCast, ← pow_mul, h_step_hyp_44200, inv_pow]
  have core_arithmetic_eq_lem_2660 : U.sc₂.T ^ (-9 : ℤ) = a ^ 270 := by rw [val_fld_6406]; exact hz 9
  have artin_galois_ne_zero_lem_828 : U.sc₂.T ^ (-10 : ℤ) = a ^ 300 := by rw [val_fld_6406]; exact hz 10
  have matrix_linear_eq_lem_662 : U.sc₂.T ^ (-4 : ℤ) = a ^ 120 := by rw [val_fld_6406]; exact hz 4
  have h_step_hyp_15774 : (T ^ 30)⁻¹ = a ^ 30 := by rw [h_step_hyp_44200, inv_pow]
  have coreArithmeticDef_1016 : T ^ (-10 : ℤ) = a ^ 10 := by
    rw [show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, h_step_hyp_44200, inv_pow]
  rw [core_arithmetic_eq_lem_2660, artin_galois_ne_zero_lem_828, matrix_linear_eq_lem_662, h_step_hyp_15774, coreArithmeticDef_1016]
  have hle : ∀ i j : ℕ, i ≤ j → a ^ j ≤ a ^ i := fun i j hij => pow_le_pow_of_le_one ha0.le h_le_hyp_6916 hij
  have h1 : ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ 2 * a ^ 28 := by
    calc ((sc.n : ℝ) + 1) * k * a ^ 30 ≤ (2 * T) * T * a ^ 30 := by
          gcongr
          linarith
      _ = 2 * (T * a) ^ 2 * a ^ 28 := by ring
      _ = 2 * a ^ 28 := by rw [h_step_hyp_35408]; ring
  have h2 : 2 * k * (4 * a ^ 270) * N ≤ a ^ 28 := by
    calc 2 * k * (4 * a ^ 270) * N ≤ 2 * T * (4 * a ^ 270) * T ^ 3 := by gcongr
      _ = 8 * (T * a) ^ 4 * (a ^ 28 * a ^ 238) := by ring
      _ ≤ 8 * 1 * (a ^ 28 * a ^ 1) := by
          rw [h_step_hyp_35408, one_pow]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle 1 238 (by norm_num)) (by positivity))
            (by norm_num)
      _ ≤ a ^ 28 := by
          have : 0 ≤ a ^ 28 := by positivity
          rw [pow_one]; nlinarith
  have h3 : a ^ 300 ≤ a ^ 28 := hle 28 300 (by norm_num)
  have hA : 2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300 ≤ (3 * a ^ 14) ^ 2 := by
    have : (3 * a ^ 14) ^ 2 = 9 * a ^ 28 := by ring
    have : 0 ≤ a ^ 28 := by positivity
    nlinarith
  have hS : √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 14 :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hTS : T * √(2 * (((sc.n : ℝ) + 1) * k * a ^ 30 + 2 * k * (4 * a ^ 270) * N) + a ^ 300) ≤ 3 * a ^ 13 := by
    calc _ ≤ T * (3 * a ^ 14) := by gcongr
      _ = 3 * (T * a) * a ^ 13 := by ring
      _ = 3 * a ^ 13 := by rw [h_step_hyp_35408]; ring
  have h4 : a ^ 300 ≤ a ^ 13 := hle 13 300 (by norm_num)
  have h5 : k * a ^ 120 ≤ a ^ 13 := by
    calc k * a ^ 120 ≤ T * a ^ 120 := by gcongr
      _ = (T * a) * a ^ 119 := by ring
      _ = a ^ 119 := by rw [h_step_hyp_35408]; ring
      _ ≤ a ^ 13 := hle 13 119 (by norm_num)
  have core_arithmetic_eq_lem_23628 : 5 * a ^ 13 ≤ a ^ 10 := by
    have e : a ^ 13 = a ^ 10 * a ^ 3 := by ring
    have : a ^ 3 ≤ a ^ 1 := hle 1 3 (by norm_num)
    have : 0 ≤ a ^ 10 := by positivity
    rw [e, pow_one] at *
    nlinarith
  linarith

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1348
