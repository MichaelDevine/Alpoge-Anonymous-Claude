module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod280
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLog
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe192
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticPrime
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart17

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)
  {n : ℕ} {T MatrixLinearNs540 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

open Classical in
theorem core_arithmetic_prop_of_log_card_lem (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hij : i ≠ j)
    (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ)
    (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b i m μ : ℝ) - b j m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E : I → towerBound → ZMod (p ^ n)) (hE : MatrixLinearNs1134 fun ω α => E α ω) (s : Option ℤ) (hs : zmodDef_280 p s ∉ N)
    {Θ : Type} [Fintype Θ] (Z : towerBound → Θ) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T))
    (A : Finset I) (h_step_hyp_3272 : i ∉ A) (h_inj_hyp_84 : j ∉ A) (inf_place_fld_8 : Θ → ZMod (p ^ n)) (κ : I → Θ → ZMod (p ^ n))
    (hL : card_abs_prod_le_lem (fun ω => primeZmodZmodDef_6 E i j s ω ≠ inf_place_fld_8 (Z ω)) ≤ τ)
    (hA : ∀ α ∈ A, card_abs_prod_le_lem (fun ω => E α ω ≠ κ α (Z ω)) ≤ τ) (t : ℝ≥0) (ht : (t : ℝ) ≤ MatrixLinearNs540) :
    let x := zmodDef_344 S n b E i j
    ∀ r, norm_integral_eq_of_measurable_lem (zmodDef_6 p N (IsPrimeExistsPred20 x) r) ^ 2 + 2 * N.card * sumPrimeDef_4 p n b i j A t -
        coreArithmeticDef_1238 MatrixLinearNs540 T τ (Fintype.card I) N.card ≤
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert (zmodDef_280 p s) N) (Function.update (IsPrimeExistsPred20 x) (zmodDef_280 p s) (t • IsMvpolyPolyIdealEqZeroPred12 W Z)) r) ^ 2 := by
  dsimp only
  intro r
  obtain ⟨E'', L, L', Δ, Z', hU, hF, h_step_hyp_26658, h_step_hyp_352, h1, h2⟩ :=
    combinatorics_graph_prop_of_log_card_lem_8 S b N hW hT hn hij hcard hb val_fld_3706 hsupp hint h_step_hyp_51838 hk val_fld_2332 hτ h_eq_hyp_2388 E hE s hs Z IsConvexMeasureExistsPred82 hΘ A
      h_step_hyp_3272 h_inj_hyp_84 inf_place_fld_8 κ hL hA t ht
  have hint' : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b j m μ ≤ b i m μ ∧ b i (m + 1) μ ≤ b j m μ := fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, b i m μ = b j m μ ∨
      (2 * μ / N.card ≤ (b i m μ : ℝ) - b j m μ ∧ (b i m μ : ℝ) - b j m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b i m μ : ℝ) - b j m μ = 0
    · left
      exact NNReal.coe_injective (sub_eq_zero.mp h0)
    · right
      exact ⟨(val_fld_2332 m μ h0).2.1, (val_fld_2332 m μ h0).2.2⟩
  have hex := core_arithmetic_prop_of_card_zmod_lem S i j b N hW hij hb hint' hd h_step_hyp_51838 hk E'' hU hs hF h_step_hyp_26658 A h_step_hyp_3272 h_inj_hyp_84 h_step_hyp_352 t r
  have hnum := convex_measure_prop_of_log_card_lem_68 hW hT hn (hb i) (hb j) (fun m μ => val_fld_3706 i m μ) (hsupp i) hint N hk val_fld_2332 t ht
  simp only [CoreArithmeticNs3182.core_arithmetic_eq_of_zmod_lem_118] at hex ⊢
  have hφ : 0 ≤ coreArithmeticDef_620 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    unfold coreArithmeticDef_620
    exact Real.sqrt_nonneg _
  have hK : 1 ≤ 1 + (N.card : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2) := by
    have := mul_nonneg (sq_nonneg (N.card : ℝ)) hφ
    linarith
  have val_fld_1524 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
  have h4 : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left val_fld_1524 hB
  have h5 : MatrixLinearNs540 ^ 2 * T ^ 4 ≤ MatrixLinearNs540 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2)) :=
    le_mul_of_one_le_right (by positivity) hK
  have h_step_hyp_43784 : 2 * (10 ^ 3 * MatrixLinearNs540 ^ 2 * T ^ 4 *
      (1 + (N.card : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (Fintype.card I : ℝ) * τ) (3 * T ^ 2))) + 100 * MatrixLinearNs540 ^ 2 * T ^ 2 ≤
      coreArithmeticDef_1238 MatrixLinearNs540 T τ (Fintype.card I) N.card := by
    unfold coreArithmeticDef_1238
    nlinarith
  unfold sumPrimeDef_4
  linear_combination h1 + hex + h2 + 2 * hnum + h_step_hyp_43784

end AnalyticZeroFree.Field
