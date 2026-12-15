module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs682MeasurableExists6
public import Proofs.ConvexMeasure.ConvexMeasureNs1284ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → Node2}

private theorem convex_measure_eq_lem_5270 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (t • γ) = t • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ := by
  funext j μ
  simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp

private theorem convex_measure_eq_lem_6308 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) =
      S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by
    simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 (p := p) hUI (1 : ℝ≥0)
  rw [MatrixLinearNs2396.supp_eq_lem_50, S.matrix_linear_exists_lem_846 h_step_hyp_7150.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem
  refine congrArg (core_arithmetic_prop_lem_1546 Finset.univ) (funext fun l => ?_)
  rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  exact (AnalyticZeroFree.Cone.convex_measure_eq_of_measurable_lem_34 S (AnalyticZeroFree.ConvexMeasureNs1286.measurable_le_lem_24 hUo.measurableSet)
    ⟨p, AnalyticZeroFree.Cone.ConvexMeasureNs2132.artin_galois_le_of_val_lem hW hUI⟩ le_rfl
    (MatrixLinearNs2396.matrix_linear_eq_lem_8334 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0))) hcg)

theorem convex_measure_le_lem_228 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (δ σ : ℝ≥0) (w : Node2) {MatrixLinearNs258 : W.M.F} (hWp : ConvexMeasureNs956 MatrixLinearNs258)
    (hneg : 0 ≤ tensorLiouvilleDef_126 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) MatrixLinearNs258) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U δ σ) (zmodDef_382 ι r) w) MatrixLinearNs258 ≤ 0 := by
  set t : Fin (r + 1) → ℝ≥0 := fun i => δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) with h_step_hyp_45322
  set K : ℝ≥0 := ∑ i, t i with h_step_hyp_26958
  have cardSumDef_10 : ∀ i, t i ≤ K := fun i => Finset.single_le_sum (fun j _ => (zero_le : (0 : ℝ≥0) ≤ t j)) (Finset.mem_univ i)
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850
  have hT : convexMeasureDef_104 r U δ σ = fun i => t i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext i
    show AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • artinGaloisDef_1432 U) = _
    rw [convex_measure_eq_lem_5270]
  have hC : IsConvexMeasureEqPred56 1 (fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) := fun _ => hst
  have hA : IsConvexMeasureEqPred56 1 (convexMeasureDef_104 r U δ σ) := by
    rw [hT]
    exact fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 (t i) hst
  have hB : IsConvexMeasureEqPred56 1 (fun i : Fin (r + 1) => (K - t i) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) :=
    fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 (K - t i) hst
  have hsum : convexMeasureDef_104 r U δ σ + (fun i : Fin (r + 1) => (K - t i) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) =
      K • fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    rw [hT]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← add_smul, add_tsub_cancel_of_le (cardSumDef_10 i)]
  have prod_prop_lem : IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U δ σ) (zmodDef_382 ι r) w ⊞₂
      IsAbsZmodPropPred8 S 1 (fun i : Fin (r + 1) => (K - t i) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) w =
      K • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
    rw [← convex_measure_eq_lem_5826 S hA hB IsConvexMeasureExistsPred82, hsum, convex_measure_eq_lem_6202 S hC K IsConvexMeasureExistsPred82, convex_measure_eq_lem_7518 S hC (fun _ => rfl) IsConvexMeasureExistsPred82,
      convex_measure_eq_lem_6308 S hW hUo hUI h_step_hyp_7150]
  have h_step_hyp_50910 : S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) ⊞₂ S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) = 0 :=
    (S.matrix_linear_prop_lem_890 h_step_hyp_7150 0 (r + 1)).1
  have h1 := convex_measure_le_lem_3684 MatrixLinearNs258 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U δ σ) (zmodDef_382 ι r) w)
    (IsAbsZmodPropPred8 S 1 (fun i : Fin (r + 1) => (K - t i) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) w)
  rw [prod_prop_lem, convex_measure_eq_lem_5064] at h1
  have h2 := convex_measure_le_lem_3684 MatrixLinearNs258 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1))
  rw [h_step_hyp_50910, convex_measure_eq_zero_lem_128] at h2
  have h3 := convex_measure_le_lem_772 S hB IsConvexMeasureExistsPred82 w hWp
  rw [convex_measure_eq_lem_500] at h3 hneg
  rw [convex_measure_eq_lem_500]
  have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
  have h4 : (K : ℝ) * tensorLiouvilleDef_126 MatrixLinearNs258 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hK0 (by linarith)
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
