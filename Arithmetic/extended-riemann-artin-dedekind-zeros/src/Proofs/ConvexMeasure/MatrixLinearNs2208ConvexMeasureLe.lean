module
public import Proofs.WittSubspace.ConvexMeasureNs188CardAbsSum
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem convex_measure_le_lem_1152 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
  unfold artinGaloisDef_1432
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    have h := (hUI hμ).2
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  · simp [Set.indicator_apply, hμ]

omit [NeZero p] in
theorem convex_measure_eq_lem_5300 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) : AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun k => (hm k).const_smul t, ⟨t * B, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show t • a k μ ≤ t * B
    rw [smul_eq_mul]
    exact mul_le_mul' le_rfl (hB k μ)
  · show t • a (k + 1) μ ≤ t • a k μ
    rw [smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (hd k μ)
  · show t • a k = 0
    rw [hz k hk, _root_.smul_zero]

theorem convex_measure_eq_lem_6246 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

theorem convex_measure_prop_lem_980 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) :
    (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up.integrable_integral_eq_of_tendsto_lem = 0 ∧ (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2.integrable_integral_eq_of_tendsto_lem = 0 := by
  have hT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) := by
    intro i
    have hb : AnalyticZeroFree.ConvexMeasureNs1910 (m + 1) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) :=
      AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 (measurable_real_toNNReal.indicator hU.measurableSet)
        ⟨p, convex_measure_le_lem_1152 hUI⟩ le_rfl
    show AnalyticZeroFree.ConvexMeasureNs1910 (m + 1) ((r - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U))
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    exact convex_measure_eq_lem_5300 hb _
  have hd : (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [(witt_subspace_prop_lem_154 S ι hφ (X := X) (r := r) hU hUI ok hX).2]
    exact ((AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun i => hT (Fin.rev i))).coreArithmeticDef_824 _ (convex_measure_eq_lem_6246 ι)).integrable_integral_eq_of_tendsto_lem
  refine ⟨?_, hd⟩
  have h := (IsWittSubspaceEventuallyPred2 hφ (X := X) r).matrix_linear_eq_lem_3368.convex_measure_eq_zero_lem_692
  linarith

theorem convex_measure_eq_zero_lem_70 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 1).integrable_integral_eq_of_tendsto_lem = 0 := by
  have hT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := by
    intro i
    refine ⟨fun k => (measurable_real_toNNReal.indicator hU.measurableSet).const_smul (c i k),
      ⟨c i 0 * p, fun k μ => ?_⟩, fun k μ => ?_, fun k hk => ?_⟩
    · show c i k • artinGaloisDef_1432 U μ ≤ c i 0 * p
      rw [smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.zero_le k)) (convex_measure_le_lem_1152 hUI μ)
    · show c i (k + 1) • artinGaloisDef_1432 U μ ≤ c i k • artinGaloisDef_1432 U μ
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul' (hc.1 i (Nat.le_succ k)) le_rfl
    · show c i k • artinGaloisDef_1432 U = 0
      rw [hc.2 i k hk, _root_.zero_smul]
  exact ((AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hT).coreArithmeticDef_824 _ (MatrixLinearNs532.zmod_eq_lem_1144 (convex_measure_eq_lem_6246 ι) _)).integrable_integral_eq_of_tendsto_lem

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.MatrixLinearNs2208

end
