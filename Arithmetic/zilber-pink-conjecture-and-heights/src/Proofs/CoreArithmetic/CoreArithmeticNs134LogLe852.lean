module

public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSumPart2
public import Proofs.WittSubspace.PlacedTensorLiouvilleSubmoduleLeWittPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs134LogLe1150

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem log_le_lem_852 (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem log_le_lem_1248 {C : ℝ} (hC : 200 ≤ C) : d.IsPrimeCoprimeDisjointEqPred C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤ C * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) := by
    have := log_le_lem_852 E.PolynomialRingsNs1248
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := WittSubspaceNs838.log_card_sum_le_lem_2 d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => WittSubspaceNs838.witt_subspace_le_of_coprime_lem_2 d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold padicValLogSumDef_2
    linarith
  · have h := WittSubspaceNs838.log_card_sum_le_lem_2 d E ν hc hp hd hν
      (fun j => d.matrixDef_590 (matrixDef_310 (E.z v₀) (E.R v₀)) (matrixDef_836 (p.2 / p.1) (E.R v₀))
          ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) -
        ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => WittSubspaceNs838.log_abs_le_lem_182 d E hp hv₀ hlt hj)
    have hs := WittSubspaceNs838.log_abs_sum_mem_lem_8 d (WittSubspaceNs838.convex_measure_eq_lem_882 E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold padicValLogSumDef_2
    nlinarith

end AnalyticZeroFree.CoreArithmeticNs134
