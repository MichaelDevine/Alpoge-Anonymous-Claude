module

public import Proofs.WittSubspace.WittSubspaceNs730WittSubspaceEq
public import Proofs.ConvexMeasure.WittSubspaceNs730ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2318MetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem core_arithmetic_eq_lem_14764 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

omit [NeZero p] in
theorem convex_measure_eventually_lem_50 {P : OnePoint (AlgClosureLoc6 p) → Prop}
    (h : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → P ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) : ∀ᶠ s in Filter.cofinite, P s := by
  rw [Filter.eventually_cofinite]
  refine (Set.toFinite ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} :
    Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h0 : t = 0
    · simp [h0]
    by_cases h1 : t = 1
    · simp [h1]
    exact absurd (h (Units.mk0 t h0) h1) hs

theorem convex_measure_prop_lem_440 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) :
    (∀ y, IsConvexMeasureEqZeroPred4 (m + 1) y → IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U) →
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) η) ∧
    (IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 c U) →
      η.convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) = zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) ∧
    norm_integral_eq_of_measurable_lem η ^ 2 = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c U) ∧
    (∀ s, ConvexMeasureConeNs2 (fun (ω : towerBound) (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) (η.convex_measure_eq_lem_120 s)) ∧
    (∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) ∧
    ∀ B : WittSubspaceNs122, -sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η := by
  classical
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := core_arithmetic_eq_lem_14764 ι
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hcon := WittSubspaceNs730.combinatorics_graph_prop_of_mvpoly_poly_lem_36 S ι hφ hU hUI ok hξ hX hc hη
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem η ^ 2 = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c U) := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgClosureLoc6 p))
    have h0 : t ≠ 0 := fun h => ht (by simp [h])
    have h1 : t ≠ 1 := fun h => ht (by simp [h])
    have hf := hη.fib (Units.mk0 t h0) h1
    simp only [Units.val_mk0] at hf
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 η ((t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)), ← convex_measure_eq_zero_lem_266, hf]
    exact convex_measure_eq_lem_1112 S hU hUI ok hξ hc hc IsConvexMeasureExistsPred82 _
  have hT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hc hU.measurableSet hUI
  refine ⟨hcon, fun hg => ?_, h_step_hyp_16176, WittSubspaceNs730.polynomial_rings_exists_lem S ι hφ hU hUI ok hξ hX hc hη, fun u hu => ?_, fun B => ?_⟩
  · have h := hcon c hc hg
    have h2 := ConvexMeasureNs1422.convex_measure_le_lem_3826 η ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
      (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0)
    have val_fld_6406 : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0) ^ 2 =
        primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c U) := by
      rw [← convex_measure_eq_zero_lem_266]
      exact convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 (some 0)
    have hf : norm_integral_eq_of_measurable_lem (η.convex_measure_eq_lem_120 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) ^ 2 = primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c U) := by
      rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080]
      exact h_step_hyp_16176
    apply CoreArithmeticNs3666.CoreArithmeticNs2318.convex_measure_eq_lem_4748
    rw [hf, val_fld_6406, convex_measure_eq_lem_500]
    linarith
  · refine ge_of_tendsto (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) (convex_measure_eventually_lem_50 fun s hs => ?_)
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, hη.fib s hs, convex_measure_eq_lem_500]
    exact convex_measure_le_lem_3594 S hU hUI ok hξ hc IsConvexMeasureExistsPred82 _ hu
  · refine ge_of_tendsto (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η) (convex_measure_eventually_lem_50 fun s hs => ?_)
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, hη.fib s hs, convex_measure_eq_lem_500]
    exact convex_measure_le_lem_2932 S hU hUI ok hξ hc IsConvexMeasureExistsPred82 _ B

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904
