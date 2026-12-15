module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1286MeasurableLe24
public import Proofs.ConvexMeasure.ConvexMeasureNs682MeasurableExists6
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem convex_measure_eq_lem_4280 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) :
    zmodZmodDef_46 S 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) 0 = (r : ℝ≥0) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have h_mem_hyp_3372 : artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext i k μ
    simp only [artinGaloisDef_1596, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hT : IsConvexMeasureEqPred56 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) := by
    rw [h_mem_hyp_3372]
    intro i
    exact AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ hst
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
    simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 (p := p) hUI (1 : ℝ≥0)
  have e1 : zmodZmodDef_46 S 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) 0 = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) :=
    convex_measure_eq_lem_7518 S hT (fun _ => rfl) convex_measure_eq_lem_6850 (some 0)
  rw [e1, h_mem_hyp_3372, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (fun _ => hst) _ convex_measure_eq_lem_6850]
  congr 1
  rw [MatrixLinearNs2396.supp_eq_lem_50, S.matrix_linear_exists_lem_846 h_step_hyp_7150.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem
  refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun l => ?_)
  rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  exact (AnalyticZeroFree.Cone.convex_measure_eq_of_measurable_lem_34 S (AnalyticZeroFree.ConvexMeasureNs1286.measurable_le_lem_24 hUo.measurableSet)
    ⟨p, AnalyticZeroFree.Cone.ConvexMeasureNs2132.artin_galois_le_of_val_lem hW hUI⟩ le_rfl
    (MatrixLinearNs2396.matrix_linear_eq_lem_8334 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0))) hcg)

theorem convex_measure_mem_lem_274 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v ⊞₂ zmodZmodDef_46 S 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) 0) ⊞₂
        (3 * ((r : ℝ≥0) / 2)) • S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) = IsConvexMeasureExistsPred2 S U lam ι r v := by
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) :=
    (S.matrix_linear_prop_lem_890 h_step_hyp_7150 0 (r + 1)).1
  have h_step_hyp_53576 := ConvexMeasureNs878.convex_measure_eq_lem_526 h_eq_hyp_3362.symm (convex_measure_prop_lem_776 S hW hUo hUI h_step_hyp_7150 (r := r) (ι := ι) v)
  rw [convex_measure_eq_lem_4280 S hW hUo hUI h_step_hyp_7150]
  unfold IsConvexMeasureExistsPred2
  set Z := S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) with IsConvexMeasureExistsPred82
  set N := S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) with hN
  set A := IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v with hA
  set c : ℝ≥0 := 3 * ((r : ℝ≥0) / 2) with h_step_hyp_53444
  have h_step_hyp_50910 : Z ⊞₂ N = 0 := h_eq_hyp_3362
  have h_step_hyp_28710 : N ⊞₂ Z = 0 := h_eq_hyp_3362.symm
  have h_step_hyp_57490 : ConvexMeasureNs1122 N Z Z := (convex_measure_eq_lem_1828 h_step_hyp_50910).symm
  have e1 : A ⊞₂ (r : ℝ≥0) • Z ⊞₂ c • N = A ⊞₂ ((r : ℝ≥0) • Z ⊞₂ c • N) :=
    ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 h_step_hyp_28710 c) (h_step_hyp_53576.abs_eq_lem_10 c) ((h_step_hyp_57490.smul _).abs_eq_lem_10 c)
  have hc : (r : ℝ≥0) / 2 + r = c := by
    rw [h_step_hyp_53444]
    exact NNReal.eq (by push_cast; ring)
  have e2 : (r : ℝ≥0) • Z ⊞₂ c • N = ((r : ℝ≥0) / 2) • N := by
    have h := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 h_step_hyp_28710 (convex_measure_eq_zero_lem_1000 N Z) ((r : ℝ≥0) / 2) (r : ℝ≥0)).2
    simp only [convex_measure_eq_lem_2438] at h
    rw [hc] at h
    rw [convex_measure_eq_lem_5090]
    exact h
  rw [e1, e2]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
