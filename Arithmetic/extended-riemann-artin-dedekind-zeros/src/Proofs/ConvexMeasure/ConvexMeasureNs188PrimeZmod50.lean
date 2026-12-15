module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

def primeZmodDef_50 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j => (r - (i : ℕ)) • ω j + c j

def primeZmodDef_44 (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270 N ω j μ : ℝ) * rho r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂zmodDef_38 p

theorem convex_measure_eq_of_zmod_lem_140 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {Z : towerBound → Fin (r + 1) → ZMod (p ^ 1)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    {Δ : Type} {Z' : towerBound → Δ} (h_eq_hyp_5036 : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, ConvexMeasureNs1140 p (ω v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v))
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef_50 r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      primeZmodDef_44 p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := ConvexMeasureNs264.convex_measure_exists_of_zmod_lem_8 IsConvexMeasureExistsPred82 h_eq_hyp_5036
  have key := ConvexMeasureNs264.convex_measure_eq_of_zmod_lem_26 S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v core_arithmetic_eq_lem_15176 => (hy v core_arithmetic_eq_lem_15176).smul g) s
  have hn : ∀ x : W.M.F, norm_integral_eq_of_measurable_lem (g • x) ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 := fun x => by
    rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3466]
  have e1 : g • zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef_50 r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (ConvexMeasureNs264.primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v))
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))) (zmodDef_382 ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [abs_mem_of_zmod_lem_2]
    congr 1
    funext v
    rw [convex_measure_eq_lem_3814, ← hg]
    exact congrArg (· ⊞₂ g • y v) (ConvexMeasureNs264.convex_measure_eq_of_zmod_lem_454 S IsConvexMeasureExistsPred82 (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (zmodDef_6 p N y s), abs_mem_of_zmod_lem_2]
  exact key

end ArtinDedekindLSeries.ConvexMeasureNs188
