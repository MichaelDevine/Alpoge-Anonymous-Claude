module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs644

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_1492 {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem core_arithmetic_eq_lem_23858 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ Δ' : Type} (X : towerBound → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f' (X o)) := by
  unfold IsMvpolyPolyIdealEqZeroPred12
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem exp_le_of_log_lem_22 {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end ArtinDedekindLSeries.Base.CoreArithmeticNs644
