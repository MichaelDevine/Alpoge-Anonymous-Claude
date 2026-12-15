module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart30
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart9
import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

def coreArithmeticDef_1628 (MatrixLinearNs540 T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  coreArithmeticDef_1238 MatrixLinearNs540 T τ card k + 100 * k ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T + 10 * MatrixLinearNs540 ^ 2 * T + 1

def IsLogCardNeZeroPred (MatrixLinearNs540 T : ℝ) : ℕ := ⌈MatrixLinearNs540 ^ 2 * T ^ 2⌉₊

theorem core_arithmetic_prop_of_log_card_lem_30 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (prop_fld_186 : MatrixLinearNs540 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (hc : Function.Injective c) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ sumDef_546 n b ∧ √(sumDef_546 n b) ≤ MatrixLinearNs540 * T ∧ (∀ v, norm_integral_eq_of_measurable_lem (D.z v) ≤ √(sumDef_546 n b) + e₁) ∧
    (k : ℝ) ^ 2 * sumDef_546 n b - 2 * k * sumIntegralDef_2 n (b none) (b (some (.inr j))) -
        coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ∧
    ∀ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.A.toConvexMeasureNs210) ^ 2 ≤ 3 * T → ∀ v,
      -(sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) + (IsPrimeSumIntegralNeZeroPred n (b none) +
        sumDef_352 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        tensorLiouvilleDef_126 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  have h1 := CoreArithmeticNs2882.convex_measure_prop_of_log_card_lem_76 w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134 hint hk val_fld_2332 hlo hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, CoreArithmeticNs2882.matrix_linear_prop_of_log_card_lem w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134 hint hk val_fld_2332 hlo hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ,
    CoreArithmeticNs2882.core_arithmetic_prop_of_log_card_lem_8 w j b V c D hT hn hcard hb prop_fld_806 val_fld_3706 he₁ prop_fld_186 hsupp prop_fld_2134 hint hk val_fld_2332 hlo hlh hhi hV prop_fld_166 hτ prop_fld_1744 card_fld hc diff_on_diff_exists_lem_8 prop_fld_2334 hg hR hfin hD val_fld_5684 hε hΛ⟩

end AnalyticZeroFree
