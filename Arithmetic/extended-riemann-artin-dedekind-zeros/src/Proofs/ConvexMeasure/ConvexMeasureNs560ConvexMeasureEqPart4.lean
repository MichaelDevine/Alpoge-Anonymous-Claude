module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace ConvexMeasureNs1304

theorem convex_measure_eq_lem_6454 : DependsOn (val_iff_lem_8 (p := p) ι r) ((IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  intro ω ω' h
  funext l
  exact prime_eq_zero_lem_4 (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem convex_measure_prop_lem_956 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) (IsConvexMeasureExistsPred2 S U lam ι r v) := by
  have h1 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v) :=
    ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (abs_eq_lem_228 S (convex_measure_prop_lem_216 hW hUo hUI) convex_measure_eq_lem_6850 v) convex_measure_eq_lem_6454
  have h2 := (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).2.2
  exact (closed_disjoint_abs_exists_lem _).1.box _ h1 _ ((closed_disjoint_abs_exists_lem _).1.smul _ _ h2)

theorem convex_measure_prop_lem_1576 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    ConvexMeasureConeNs14 (IsConvexMeasureExistsPred2 S U lam ι r v) := by
  obtain ⟨h_eq_hyp_3362, hN, hL⟩ := S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)
  have h_mem_hyp_3538 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) :=
    MatrixLinearNs2396.zmod_eq_lem_348 S h_step_hyp_7150.pf le_rfl
  have h_le_hyp_13008 : ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) := by
    rw [MatrixLinearNs2396.matrix_linear_eq_lem_3950 S h_step_hyp_7150.pf]
    exact (MatrixLinearNs2396.matrix_linear_prop_lem_334 (fun l => MatrixLinearNs2396.zmod_eq_lem_256 S h_step_hyp_7150.pf (MatrixLinearNs2396.matrix_linear_eq_lem_8334 l)) (r + 1)).1
  exact (convex_measure_prop_lem_938 (ConvexMeasureNs878.abs_eq_lem_516 h_eq_hyp_3362) ⟨hN, ⟨_, hL⟩⟩ ⟨h_le_hyp_13008, ⟨_, h_mem_hyp_3538⟩⟩
    (abs_eq_lem_548 S (convex_measure_prop_lem_216 hW hUo hUI) convex_measure_eq_lem_6850 v) (convex_measure_prop_lem_776 S hW hUo hUI h_step_hyp_7150 v) _).1

end ConvexMeasureNs1304

open ConvexMeasureNs1304 in
theorem convex_measure_prop_of_zmod_lem_20 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) {y : W.M.F}
    (hy : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W y) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsConvexMeasureExistsPred2 S U lam ι r u) (IsConvexMeasureExistsPred2 S U lam ι r v) y :=
  (convex_measure_eq_zero_lem_976 (convex_measure_prop_lem_1558 S hW hUo hUI h_step_hyp_7150 huv)
    ⟨convex_measure_prop_lem_1576 S hW hUo hUI h_step_hyp_7150 u, ConvexMeasureNs878.convex_measure_iff_lem_40.2 (convex_measure_prop_lem_956 S hW hUo hUI h_step_hyp_7150 u)⟩
    ⟨convex_measure_prop_lem_1576 S hW hUo hUI h_step_hyp_7150 v, ConvexMeasureNs878.convex_measure_iff_lem_40.2 (convex_measure_prop_lem_956 S hW hUo hUI h_step_hyp_7150 v)⟩ hy).1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
