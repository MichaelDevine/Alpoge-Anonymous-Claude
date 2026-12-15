module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
public import Proofs.ConvexMeasure.MatrixLinearNs1134ConvexMeasure14
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsEqZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime]

theorem integral_eq_lem_52 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * convex_measure_eq_lem_5644 k f μ ∂zmodDef_38 p) -
        (k : ℝ) ^ 2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ) ^ 2 ∂zmodDef_38 p + ∫ μ, ((f - convex_measure_eq_lem_5644 k f) μ : ℝ) ^ 2 ∂zmodDef_38 p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (convex_measure_eq_lem_5644 k f μ : ℝ) - f μ) :=
  ConvexMeasureNs1870.integral_eq_lem_398 k hf

variable {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

theorem zmod_eq_lem_708 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_hyp_2180 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂))
    (s : ℤ) :
    dist (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) (fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  ConvexMeasureNs1870.zmod_eq_lem_378 D hk hkp hf hfμ hhi h_mem_hyp_2180 he s

omit [W.IsDense] in
theorem convex_measure_eq_lem_6062 {k : ℕ} (hkp : k ≤ p) (E : ConvexMeasureNs2026.Data2 W.M k)
    (hg : ∀ v, E.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p), 1) = IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) E.z s :=
  (convex_measure_eq_lem_7674 p (ConvexMeasureNs64.inj_eq_lem_146 (AlgClosureLoc6 p) p hkp) W.mass E
    (fun v => (hg v).trans (ConvexMeasureNs64.matrix_linear_eq_lem_3684 (AlgClosureLoc6 p) v)) s).symm

omit [W.IsDense] in
theorem sum_le_lem_1186 (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : ConvexMeasureNs2026.Data2 W.M k)
    (hg : ∀ v, E.g v = matrixMatrixDef_262 _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p), 1)) (c.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) x s)) ≤
      ∑ v, dist (E.z v) (c.convexMeasureDef_4 (x v)) := by
  have hc := ConvexMeasureNs64.inj_eq_lem_146 (AlgClosureLoc6 p) p hkp
  have h : c.convexMeasureDef_4 (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) x s) = IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) (fun v => c.convexMeasureDef_4 (x v)) s :=
    (convex_measure_prop_lem_618 p hc c.φ (c.matrixLinearDef_900 Unit) x s).symm
  rw [convex_measure_eq_lem_6062 hkp E hg s, h]
  exact sum_le_lem_792 p hc _ _ s

end AnalyticZeroFree
