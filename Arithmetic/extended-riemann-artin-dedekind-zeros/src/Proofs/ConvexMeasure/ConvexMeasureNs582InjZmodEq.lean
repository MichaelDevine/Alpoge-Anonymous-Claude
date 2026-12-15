module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs582

theorem inj_zmod_eq_of_abs_lem {κ m N n : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    {IsMatrixLinearNePred4 : ℝ} (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (hn : 2 * IsMatrixLinearNePred4 < (2 : ℝ) ^ n) :
    Function.Injective fun (x : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((convexMeasureDef_790 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((convexMeasureDef_790 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ convexMeasureDef_790 𝓔 N y α - convexMeasureDef_790 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (convexMeasureDef_790 𝓔 N x α) (convexMeasureDef_790 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(convexMeasureDef_790 𝓔 N y α : ℝ) - convexMeasureDef_790 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(convexMeasureDef_790 𝓔 N y α : ℝ) - convexMeasureDef_790 𝓔 N x α| ≤ |(convexMeasureDef_790 𝓔 N y α : ℝ)| + |(convexMeasureDef_790 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ IsMatrixLinearNePred4 + IsMatrixLinearNePred4 := add_le_add (hR y α) (hR x α)
      _ = 2 * IsMatrixLinearNePred4 := by ring
      _ < 2 ^ n := hn
  have hz : |convexMeasureDef_790 𝓔 N y α - convexMeasureDef_790 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|convexMeasureDef_790 𝓔 N y α - convexMeasureDef_790 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs582
