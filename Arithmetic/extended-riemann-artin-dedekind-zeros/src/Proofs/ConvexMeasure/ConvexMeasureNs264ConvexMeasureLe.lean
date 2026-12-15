module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382

public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasure996
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.MatrixLinear.MatrixLinearNs576ZmodEqLin
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem
public import Proofs.ConvexMeasure.ConvexMeasureNs450ZmodMem34
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.MatrixLinear.ConvexMeasureNs1600StateMatrixLinear1454Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794OneConvexMeasure904Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmeticZmodPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.ConvexMeasure.ConvexMeasureNs1080ConvexMeasure186

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

private theorem convex_measure_le_lem_2752 (a b : AbsAbsStruct r) : 0 ≤ primeSumPrimeDef p 1 a b := by
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4 primeIntegralPrimeDef
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg fun μ => ?_
  positivity

private theorem convex_measure_eq_lem_3274 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (ι : ℕ ↪ ℕ) (w : Node2) :
    norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w) ^ 2 = primeSumPrimeDef p 1 a a := by
  have hU : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850 (ι := ι)
  rw [← convex_measure_eq_zero_lem_266]
  exact convex_measure_eq_lem_1360 S ha ha hU w

private theorem convex_measure_prop_of_zmod_lem_130 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → Node2} (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : Node2) {y : W.M.F}
    (hy : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W y) :
    IsConvexMeasureEqPred28 (zmodDef_292 S U lam ι r ℓ) (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w ⊞₂ y) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)))
        (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w ⊞₂ y) := by
  refine ⟨?_, ConvexMeasureNs1600.convex_measure_eq_lem_6714 (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).1.symm
    (convex_measure_prop_lem_996 S hW hUo hUI h_step_hyp_7150 ha haU w) (convex_measure_prop_lem_84 S hW hUo hUI h_step_hyp_7150 hy)⟩
  have h1 := convex_measure_prop_lem_666 S (ι := ι) hW hUo hUI h_step_hyp_7150 hℓ ha haU w
  have h2 := convex_measure_prop_lem_54 S (ι := ι) (r := r) hW hUo hUI h_step_hyp_7150 hℓ hy
  have hT := convex_measure_prop_lem_1798 S (ι := ι) (r := r) hW hUo hUI h_step_hyp_7150 hℓ
  rw [CombinatoricsGraphNs794.zmod_iff_lem_48 (p := p)] at h1 h2 ⊢
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by
    intro h
    exact zero_ne_one (OnePoint.coe_injective h)
  have h_coeff_eq_zero_hyp_8 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have h_integrable_hyp_120 : ((1 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 1
  exact ⟨ConvexMeasureNs1600.convex_measure_eq_lem_6714 (hT.matrix_linear_eq_lem_3368 _ _ matrix_linear_le_lem_662) h1.1 h2.1, ConvexMeasureNs1600.convex_measure_eq_lem_6714 (hT.matrix_linear_eq_lem_3368 _ _ h_coeff_eq_zero_hyp_8) h1.2.1 h2.2.1,
    ConvexMeasureNs1600.convex_measure_eq_lem_6714 (hT.matrix_linear_eq_lem_3368 _ _ h_integrable_hyp_120) h1.2.2 h2.2.2⟩

private theorem convex_measure_le_of_zmod_lem_140 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → Node2} (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a)
    (matrix_eq_lem_2288 : ConvexMeasureNs1216 p a) (w v : OnePoint (ZMod p)) :
    0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ w)) (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) (ℓ v)) := by
  have hU : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850 (ι := ι)
  have hUT := ConvexMeasureNs560.convex_measure_prop_lem_216 (r := r) hW hUo hUI
  by_cases hwv : w = v
  · subst hwv
    rw [convex_measure_eq_lem_1360 S hUT ha hU]
    exact convex_measure_le_lem_2752 _ _
  · have hc : Node2.IsSubmoduleIffPred p (ℓ v) ≠ Node2.IsSubmoduleIffPred p (ℓ w) := by rw [hℓ, hℓ]; exact Ne.symm hwv
    rw [convex_measure_eq_lem_7678 S hUT ha ConvexMeasureNs560.convex_measure_eq_lem_5950.1                             matrix_eq_lem_2288 hU hc]
    exact convex_measure_le_lem_2752 _ _

private theorem tensorLiouvilleDef_8 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) {ℓ : OnePoint (ZMod p) → Node2} (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    (N : Finset (OnePoint (ZMod p))) {IsCombinatoricsGraphLtPred14 : OnePoint (ZMod p) → AbsAbsStruct r} (hr : ∀ v, IsConvexMeasureEqPred56 1 (IsCombinatoricsGraphLtPred14 v))
    (h_poly_hyp_18 : ∀ v, ∀ i j, ∀ μ ∈ U, IsCombinatoricsGraphLtPred14 v i j μ = 0) (hrf : ∀ v, ConvexMeasureNs1216 p (IsCombinatoricsGraphLtPred14 v))
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W (y v))
    (δ σ : ℝ≥0) (w s : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U δ σ) (zmodDef_382 ι r) (ℓ w))
      (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) = 0 := by
  set x : OnePoint (ZMod p) → W.M.F := fun v => IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v with h_step_hyp_6264
  set Y := zmodDef_6 p N x s with h_step_hyp_54166
  set IsMatrixLinearExistsPred640 := S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) with h_step_hyp_58876
  set h_ne_hyp_412 := S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) with h_step_hyp_25878
  have hU : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850 (ι := ι)
  obtain ⟨h_eq_hyp_3362, h_le_hyp_12796, h_le_hyp_7124⟩ := S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)
  have h_mem_hyp_3538 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) IsMatrixLinearExistsPred640 := MatrixLinearNs2396.zmod_eq_lem_348 S h_step_hyp_7150.pf le_rfl
  have h_le_hyp_13008 : ConvexMeasureConeNs14 IsMatrixLinearExistsPred640 := by
    rw [h_step_hyp_58876, MatrixLinearNs2396.matrix_linear_eq_lem_3950 S h_step_hyp_7150.pf]
    exact (MatrixLinearNs2396.matrix_linear_prop_lem_334 (fun l => MatrixLinearNs2396.zmod_eq_lem_256 S h_step_hyp_7150.pf (MatrixLinearNs2396.matrix_linear_eq_lem_8334 l)) (r + 1)).1
  have complex_analytic_eq_lem_858 : IsMatrixLinearExistsPred640 ⊞₂ h_ne_hyp_412 = 0 := h_eq_hyp_3362
  have h_step_hyp_44972 : h_ne_hyp_412 ⊞₂ IsMatrixLinearExistsPred640 = 0 := by rw [convex_measure_eq_lem_5090]; exact complex_analytic_eq_lem_858
  have h_step_hyp_24042 : ∀ v ∈ N, tensorLiouvilleDef_126 (x v) IsMatrixLinearExistsPred640 = 0 ∧ tensorLiouvilleDef_126 (x v) h_ne_hyp_412 = 0 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨-, h_step_hyp_18182, hyz⟩ := convex_measure_eq_zero_lem_976 (ConvexMeasureNs878.abs_eq_lem_516 h_eq_hyp_3362) ⟨h_le_hyp_12796, ConvexMeasureNs878.convex_measure_iff_lem_40.2 h_le_hyp_7124⟩
      ⟨h_le_hyp_13008, ConvexMeasureNs878.convex_measure_iff_lem_40.2 h_mem_hyp_3538⟩ (hy v core_arithmetic_eq_lem_15176)
    have t1 := ArtinDedekindLSeries.MatrixLinearNs576.matrix_linear_le_lem_1558 S (ι := ι) h_step_hyp_7150 (hr v) (h_poly_hyp_18 v) (ℓ v)
    have t2 := ArtinDedekindLSeries.MatrixLinearNs576.matrix_linear_le_lem_472 S (ι := ι) h_step_hyp_7150 (hr v) (h_poly_hyp_18 v) (ℓ v)
    change 0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v)) IsMatrixLinearExistsPred640 at t1
    change 0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v)) h_ne_hyp_412 at t2
    have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 IsMatrixLinearExistsPred640 (IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v)) (y v)
    have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3684 h_ne_hyp_412 (IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v)) (y v)
    have o := convex_measure_le_lem_3018 complex_analytic_eq_lem_858 (x v)
    rw [convex_measure_eq_lem_500 IsMatrixLinearExistsPred640, convex_measure_eq_lem_500 IsMatrixLinearExistsPred640, convex_measure_eq_lem_500 IsMatrixLinearExistsPred640] at mvpoly_poly_eq_lem_1986
    rw [convex_measure_eq_lem_500 h_ne_hyp_412, convex_measure_eq_lem_500 h_ne_hyp_412, convex_measure_eq_lem_500 h_ne_hyp_412] at polynomial_rings_eq_lem_4406
    rw [convex_measure_eq_lem_500] at h_step_hyp_18182 hyz
    constructor <;> linarith
  have h_step_hyp_30768 : tensorLiouvilleDef_126 Y IsMatrixLinearExistsPred640 = 0 := ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 complex_analytic_eq_lem_858 h_step_hyp_24042 s
  have h_step_hyp_32994 : tensorLiouvilleDef_126 Y h_ne_hyp_412 = 0 := ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 h_step_hyp_44972 (fun v core_arithmetic_eq_lem_15176 => (h_step_hyp_24042 v core_arithmetic_eq_lem_15176).symm) s
  obtain ⟨w', hw'⟩ : ∃ w' : OnePoint (ZMod p), w' ≠ w := by
    by_cases hs : w = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hs]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, Ne.symm hs⟩
  have matrix_linear_exists_lem_288 : ∀ u : OnePoint (ZMod p), ∀ v ∈ N, 0 ≤ tensorLiouvilleDef_126 (x v) (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ u)) := by
    intro u v core_arithmetic_eq_lem_15176
    have e1 := convex_measure_le_of_zmod_lem_140 S hW hUo hUI ι hℓ (hr v) (hrf v) u v
    have e2 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u)) (y v) = 0 :=
      disjoint_eq_zero_lem_6 (abs_eq_lem_548 S (ConvexMeasureNs560.convex_measure_prop_lem_216 hW hUo hUI) hU _) (ConvexMeasureNs1080.convex_measure_prop_lem_186 S (ConvexMeasureNs560.convex_measure_prop_lem_216 hW hUo hUI) ι _)
        (hy v core_arithmetic_eq_lem_15176)
    have mvpoly_poly_eq_lem_1986 := convex_measure_le_lem_3684 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u)) (IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v)) (y v)
    have polynomial_rings_eq_lem_4406 := convex_measure_le_lem_3684 (x v) (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u)) (((r : ℝ≥0) / 2) • h_ne_hyp_412)
    rw [convex_measure_eq_lem_5064, (h_step_hyp_24042 v core_arithmetic_eq_lem_15176).2, mul_zero] at polynomial_rings_eq_lem_4406
    rw [convex_measure_eq_lem_500 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u)) (x v)] at mvpoly_poly_eq_lem_1986
    change _ ≤ tensorLiouvilleDef_126 (x v) (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_hyp_412) at polynomial_rings_eq_lem_4406
    have : tensorLiouvilleDef_126 (x v) (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ u)) =
        tensorLiouvilleDef_126 (x v) (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ u) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_hyp_412) := rfl
    linarith
  have h_mem_hyp_1784 : Node2.IsSubmoduleIffPred p (ℓ w) ≠ Node2.IsSubmoduleIffPred p (ℓ w') := by rw [hℓ, hℓ]; exact Ne.symm hw'
  have h_step_hyp_54436 : ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ w) ⊞₂ ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ w') = 0 :=
    ConvexMeasureNs560.convex_measure_prop_lem_1558 S hW hUo hUI h_step_hyp_7150 h_mem_hyp_1784
  have h_step_hyp_34030 : tensorLiouvilleDef_126 Y (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ w)) = 0 := by
    refine ConvexMeasureNs450.convex_measure_eq_zero_of_zmod_lem_44 h_step_hyp_54436 (fun v core_arithmetic_eq_lem_15176 => ?_) s
    have a1 := matrix_linear_exists_lem_288 w v core_arithmetic_eq_lem_15176
    have a2 := matrix_linear_exists_lem_288 w' v core_arithmetic_eq_lem_15176
    have o := convex_measure_le_lem_3018 h_step_hyp_54436 (x v)
    constructor <;> linarith
  have h_step_hyp_13314 : ConvexMeasureNs1122 h_ne_hyp_412 IsMatrixLinearExistsPred640 Y := by
    have hk := card_eq_lem_32 (C := N) (z := x) (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362)
      (fun v core_arithmetic_eq_lem_15176 => (convex_measure_prop_of_zmod_lem_130 S hW hUo hUI h_step_hyp_7150 ι hℓ (hr v) (h_poly_hyp_18 v) (ℓ v) (hy v core_arithmetic_eq_lem_15176)).2) s
    exact (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362) Y).1 hk
  have h_step_hyp_45636 : ConvexMeasureNs1122 h_ne_hyp_412 IsMatrixLinearExistsPred640 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ w)) :=
    (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 (FilteredRingGrading.ConvexMeasureShiftNs.symm h_eq_hyp_3362) _).1 (ConvexMeasureNs560.convex_measure_prop_lem_776 S hW hUo hUI h_step_hyp_7150 (ℓ w))
  have h_step_hyp_7742 : tensorLiouvilleDef_126 Y (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ w)) = 0 := by
    have h := ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h_step_hyp_44972 ((r : ℝ≥0) / 2)) (h_step_hyp_45636.abs_eq_lem_10 _) (h_step_hyp_13314.abs_eq_lem_10 _)
    have e : tensorLiouvilleDef_126 Y (ConvexMeasureNs560.IsConvexMeasureExistsPred2 S U lam ι r (ℓ w)) =
        tensorLiouvilleDef_126 Y (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) (ℓ w) ⊞₂ ((r : ℝ≥0) / 2) • h_ne_hyp_412) := rfl
    rw [← e, h_step_hyp_34030, convex_measure_eq_lem_5064, h_step_hyp_32994, mul_zero, add_zero] at h
    exact h.symm
  rw [ConvexMeasureNs1080.convex_measure_eq_lem_638 S hW hUo hUI h_step_hyp_7150 ι δ σ (ℓ w), convex_measure_eq_lem_500]
  have h := ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 complex_analytic_eq_lem_858 (σ - δ * (r : ℝ≥0) / 2)) ((h_step_hyp_45636.symm.smul δ).abs_eq_lem_10 _)
    (h_step_hyp_13314.symm.abs_eq_lem_10 _)
  rw [h, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h_step_hyp_7742, h_step_hyp_30768, mul_zero, mul_zero, add_zero]

theorem convex_measure_prop_of_disjoint_zmod_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p ∧ ∃ lam : ℝ≥0, ConvexMeasureSitesNs2 p (artinGaloisDef_1432 (U k)) lam)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p)))
    (a b : OnePoint (ZMod p) → κ → ℝ≥0) (ι : ℕ ↪ ℕ) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v)
    {Δ : Type} {Z' : towerBound → Δ} (hZ' : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).IsConvexMeasureLePred66 Z')
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k)))
            (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k)))
        (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))) 0 + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  classical
  have hUo : ∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p := fun k => ⟨(hU k).1, (hU k).2.1⟩
  have hoff : ∀ v ∈ N, (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W (y v) := fun v core_arithmetic_eq_lem_15176 => ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (hy v core_arithmetic_eq_lem_15176) hZ'
  have h_le_hyp_12414 : ∀ (c : κ → ℝ≥0) (T : Finset κ), Measurable (∑ k ∈ T, c k • artinGaloisDef_1432 (U k)) ∧
      ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, c k • artinGaloisDef_1432 (U k)) μ ≤ B := fun c T => ConvexMeasureNs1080.sum_le_of_measurable_lem_4 U hUo c T
  have val_fld_5822 : ∀ (v : OnePoint (ZMod p)) (T : Finset κ),
      IsConvexMeasureEqPred56 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ T, a v k • artinGaloisDef_1432 (U k))) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ T, b v k • artinGaloisDef_1432 (U k)))) :=
    fun v T => ConvexMeasureNs1080.convex_measure_prop_of_measurable_lem_58 (h_le_hyp_12414 (a v) T).1 (h_le_hyp_12414 (b v) T).1 (h_le_hyp_12414 (a v) T).2 (h_le_hyp_12414 (b v) T).2
  have key : ∀ T : Finset κ,
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ T, a v k • artinGaloisDef_1432 (U k)))
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ T, b v k • artinGaloisDef_1432 (U k)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v) s) ^ 2 =
      ∑ k ∈ T, primeSumPrimeDef p 1 (convexMeasureDef_104 r (U k) (zmodZmodDef_106 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (convexMeasureDef_104 r (U k) (zmodZmodDef_106 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hU' : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850 (ι := ι)
      have e0 : ∀ v ∈ N, IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), a v k • artinGaloisDef_1432 (U k)))
          (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), b v k • artinGaloisDef_1432 (U k)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v = y v := by
        intro v _
        have ht : primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), a v k • artinGaloisDef_1432 (U k)))
            (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), b v k • artinGaloisDef_1432 (U k))) =
            (0 : ℝ≥0) • primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), a v k • artinGaloisDef_1432 (U k)))
              (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k ∈ (∅ : Finset κ), b v k • artinGaloisDef_1432 (U k))) := by
          funext i j μ
          simp [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
        rw [ht, convex_measure_eq_lem_6202 S (val_fld_5822 v ∅) 0 hU', CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_5090, convex_measure_eq_lem_2852]
      rw [convex_measure_eq_lem_7684 e0 s]
      simp
    | insert k T hk ih =>
      obtain ⟨lam, h_step_hyp_7150⟩ := (hU k).2.2
      set IsCombinatoricsGraphLtPred14 : OnePoint (ZMod p) → AbsAbsStruct r := fun v => primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ j ∈ T, a v j • artinGaloisDef_1432 (U j)))
        (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ j ∈ T, b v j • artinGaloisDef_1432 (U j))) with h_prod_mem_hyp_4
      have hr : ∀ v, IsConvexMeasureEqPred56 1 (IsCombinatoricsGraphLtPred14 v) := fun v => val_fld_5822 v T
      have h_poly_hyp_18 : ∀ v, ∀ i j, ∀ μ ∈ U k, IsCombinatoricsGraphLtPred14 v i j μ = 0 := by
        intro v i j μ hμ
        simp only [h_prod_mem_hyp_4, primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
        split_ifs
        · simp only [Pi.add_apply, Pi.smul_apply, ConvexMeasureNs1080.sum_eq_zero_of_disjoint_lem_2 U hdisj (a v) hk μ hμ,
            ConvexMeasureNs1080.sum_eq_zero_of_disjoint_lem_2 U hdisj (b v) hk μ hμ, add_zero]
          exact smul_zero _
        · simp
      have hrf : ∀ v, ConvexMeasureNs1216 p (IsCombinatoricsGraphLtPred14 v) := fun v => ConvexMeasureNs1080.measurable_prime_sum_exists_lem _ _
      set x : OnePoint (ZMod p) → W.M.F := fun v => IsAbsZmodPropPred8 S 1 (IsCombinatoricsGraphLtPred14 v) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v with hx
      have h_prod_hyp_2 : ∀ v, IsConvexMeasureEqPred56 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (a v k • artinGaloisDef_1432 (U k))) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (b v k • artinGaloisDef_1432 (U k)))) := by
        intro v
        have h := val_fld_5822 v {k}
        simpa using h
      have e1 : ∀ v ∈ N, IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ j ∈ insert k T, a v j • artinGaloisDef_1432 (U j)))
          (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ j ∈ insert k T, b v j • artinGaloisDef_1432 (U j)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ y v =
          IsAbsZmodPropPred8 S 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ((fun v => a v k) v • artinGaloisDef_1432 (U k)))
            (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ((fun v => b v k) v • artinGaloisDef_1432 (U k)))) (zmodDef_382 ι r) (ℓ v) ⊞₂ x v := by
        intro v core_arithmetic_eq_lem_15176
        rw [Finset.sum_insert hk, Finset.sum_insert hk, ConvexMeasureNs1080.convex_measure_eq_lem_4856]
        exact ConvexMeasureNs1080.IsMvpolyPolyEqPred34 S (h_prod_hyp_2 v) (hr v) ι (ℓ v) (hoff v core_arithmetic_eq_lem_15176)
      have hkx : ∀ v ∈ N, IsConvexMeasureEqPred28 (zmodDef_292 S (U k) lam ι r ℓ) (x v) := fun v core_arithmetic_eq_lem_15176 =>
        (convex_measure_prop_of_zmod_lem_130 S hW (hU k).1 (hU k).2.1 h_step_hyp_7150 ι hℓ (hr v) (h_poly_hyp_18 v) (ℓ v) (hoff v core_arithmetic_eq_lem_15176)).1
      have artin_galois_exists_lem_838 : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 (U k)) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 (U k)) ι (low p 0 (r + 1))) (x v) :=
        fun v core_arithmetic_eq_lem_15176 => (convex_measure_prop_of_zmod_lem_130 S hW (hU k).1 (hU k).2.1 h_step_hyp_7150 ι hℓ (hr v) (h_poly_hyp_18 v) (ℓ v) (hoff v core_arithmetic_eq_lem_15176)).2
      rw [convex_measure_eq_lem_7684 e1 s, convex_measure_eq_of_zmod_lem_476 S hW (hU k).1 (hU k).2.1 h_step_hyp_7150 hℓ N (fun v => a v k) (fun v => b v k) hkx artin_galois_exists_lem_838 s,
        convex_measure_le_lem_3988, tensorLiouvilleDef_8 S hW (hU k).1 (hU k).2.1 h_step_hyp_7150 ι hℓ N hr h_poly_hyp_18 hrf hoff _ _ _ s, ih,
        convex_measure_eq_lem_3274 S (ConvexMeasureNs1080.convex_measure_prop_lem_1210 hW (hU k).1 (hU k).2.1 _ _) ι, Finset.sum_insert hk]
      ring
  have h := key Finset.univ
  have h2 := ConvexMeasureNs1080.sum_le_of_disjoint_zmod_lem (r := r) U hUo hdisj N a b
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
