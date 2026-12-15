module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs682MeasurableExists6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem convex_measure_eq_lem_6850 : MatrixLinearNs1134 (val_iff_lem_8 (p := p) ι r) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p 0) l) ω) = val_iff_lem_8 (p := p) ι r := by
    funext ω l
    simp only [val_iff_lem_8]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

omit [W.IsDense] in
theorem convex_measure_prop_lem_216 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) : IsConvexMeasureEqPred56 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := by
  intro i
  have h := AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext k μ
    simp only [convexMeasureDef_56, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ h

theorem convex_measure_eq_zero_lem_1066 : ∀ i j, ∀ μ ∉ U, convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) i j μ = 0 := by
  intro i j μ hμ
  simp only [convexMeasureDef_56, Pi.smul_apply]
  unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
  split_ifs
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  · simp

theorem convex_measure_eq_lem_5950 : IsConvexMeasureLePred148 p (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [convexMeasureDef_56, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [convexMeasureDef_56, Pi.smul_apply]
    unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
    rw [if_neg (by omega)]
    simp

theorem convex_measure_eq_lem_5482 : IsPrimeLePred16 p (fun μ => μ.toNNReal) (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) j μ ≤ μ.toNNReal := by
    unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [convexMeasureDef_56, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
