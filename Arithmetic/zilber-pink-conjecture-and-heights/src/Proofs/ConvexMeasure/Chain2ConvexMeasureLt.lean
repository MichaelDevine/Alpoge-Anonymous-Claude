module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs16SitesConvexMeasureSites
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
theorem _root_.Arithmetic2.ConvexMeasureNs16.convex_measure_lt_lem_328 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ConvexMeasureConeNs24 s := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 100 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3816 100 2 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_2518] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace ConvexMeasureConeNs24
variable {s : Sc} (h : ConvexMeasureConeNs24 s)
include h
end ConvexMeasureConeNs24
theorem _root_.Arithmetic2.ConvexMeasureNs16.log_le_lem_1560 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ k ≤ m,
    400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_2348 n h,
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_1032 n C₀ hm),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := by
    have := Real.log_le_self (x := s.ArtinGaloisStruct12 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.CoreArithmeticNs2686 at this
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) :=
    calc ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ * s.ArtinGaloisStruct12 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.CoreArithmeticNs2686 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.CoreArithmeticNs2686
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_198 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, 1 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_2348 n h,
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.CoreArithmeticNs2686, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
