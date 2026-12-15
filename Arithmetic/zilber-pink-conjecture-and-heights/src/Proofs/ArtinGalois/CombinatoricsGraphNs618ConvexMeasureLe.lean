module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem CombinatoricsGraphNs232.ConvexMeasureNs1088.convex_measure_le_lem_8 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.ConvexMeasureNs1088 ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (h_step_hyp_31568 : ν ≤ S ^ 2)
    (h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E α o) →
      norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ ν) :
    w.ArtinGaloisNs110 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h
  have ht' := ht
  unfold CombinatoricsGraphNs232.ArtinGaloisNs2378 at ht'
  classical
  let E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (tau_2 S) (E P) V := by
    intro P hP
    have h_step_hyp_12922 : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [h_step_hyp_12922]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have h_eq_hyp_2368 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have val_fld_2596 : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.convex_measure_prop_of_prime_zmod_lem_10 hreg ht hy hR hν h_step_hyp_31568 h_step_hyp_16176 E val_fld_2596 core_arithmetic_eq_zero_lem_46 he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.matrix_linear_eq_lem_1110 _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end AnalyticZeroFree.Field.Quantitative
