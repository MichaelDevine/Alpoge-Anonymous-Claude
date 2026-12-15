module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs840

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem log_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    {IsMatrixLinearNePred4 : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4) (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (X : towerBound → MatrixLinearNs2330 𝓔 N) (hX : MatrixLinearNs1134 X) :
    H X ≤ κ * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊IsMatrixLinearNePred4⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have h_step_hyp_46990 : (F : ℝ) ≤ IsMatrixLinearNePred4 := Int.floor_le IsMatrixLinearNePred4
  have hmem : ∀ x α, convexMeasureDef_790 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-convexMeasureDef_790 𝓔 N x α : ℤ) : ℝ) ≤ IsMatrixLinearNePred4 := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨convexMeasureDef_790 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have h_card_eq_hyp_50 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have norm_le_lem_26 : Fintype.card (MatrixLinearNs1586 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have h_card_eq_hyp_14 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast h_card_eq_hyp_50
  have h_card_le_hyp_260 : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (3 * IsMatrixLinearNePred4) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq norm_le_lem_26)
    refine h1.trans ?_
    rw [h_card_eq_hyp_14]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * IsMatrixLinearNePred4 := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (MatrixLinearNs2330 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) h_card_le_hyp_260
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs840
