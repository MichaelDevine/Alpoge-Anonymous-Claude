module
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
import Proofs.ConvexMeasure.ConvexMeasureNs1466ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1468ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs986CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs986ConvexMeasure1102
import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace ConvexMeasureNs980

theorem core_arithmetic_eq_lem_14764 : MatrixLinearNs1134 (fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (m := m) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  simpa [IsCardAbsSumLePred2, MatrixLinearNs370.matrix_linear_exists_lem] using h

theorem convex_measure_lt_lem_26 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) =
      convexMeasureDef_830 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [convexMeasureDef_830, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem convex_measure_lt_lem_156 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    IsConvexMeasureEqZeroPred4 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem convex_measure_eq_of_measurable_lem_134 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 n (fun i => k i • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (artinGaloisDef_1432 U)) := by
  rw [convex_measure_lt_lem_26 k n U]
  exact ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 (convex_measure_lt_lem_156 _ _) hU hUI

theorem convex_measure_eq_lem_4030 (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (k • a) b = (k : ℝ) * AnalyticZeroFree.Cone.matrixMatrixDef_4 p n a b := by
  unfold AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem convex_measure_eq_lem_4992 (n : ℕ) (γ : ℝ → ℝ≥0) (a : AbsAbsStruct r) :
    primeSumPrimeDef p n (artinGaloisDef_1596 r n γ) a = primeSumPrimeDef p n (convexMeasureDef_56 r n γ) a + primePrimeDef_12 p n (convexMeasureDef_56 r n γ) a := by
  unfold primePrimeDef_12 primeSumPrimeDef
  rw [← Equiv.sum_comp Fin.revPerm (fun i => AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (convexMeasureDef_56 r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, convexMeasureDef_56, artinGaloisDef_1596, convex_measure_eq_lem_4030]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end ConvexMeasureNs980

theorem convex_measure_eq_lem_7162 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y)
    (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U)) (hgy : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U)) :
    ∃ w : W.M.F, zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) = (IsWittSubspaceEventuallyPred2 hφ (X := X) r).deriv_norm_integral_le_lem_2 ⊞₂ w ∧
      (IsWittSubspaceEventuallyPred2 hφ (X := X) r).WittSubspacePointsNs4 w ∧
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) + tensorLiouvilleDef_126 (IsWittSubspaceEventuallyPred2 hφ (X := X) r).up (wittSubspaceDef_294 (U := U) (m := m) S ι c) ≤
        tensorLiouvilleDef_126 w (wittSubspaceDef_294 (U := U) (m := m) S ι c) := by
  classical
  set Z : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω with h_step_hyp_32496
  obtain ⟨hsplit, h_witt_le_hyp⟩ := ConvexMeasureNs986.convex_measure_eq_lem_1728 S ι hφ hU hUI ok hX hy hfy
  have hfr := ConvexMeasureNs986.convex_measure_eq_lem_4998 S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit h_witt_le_hyp
  refine ⟨_, hsplit, h_witt_le_hyp, ?_⟩
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := ConvexMeasureNs980.core_arithmetic_eq_lem_14764 ι
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have ha : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 c U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hc h_step_hyp_16730 hUI
  have h_step_hyp_5276 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy h_step_hyp_16730 hUI
  have hUT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) :=
    ConvexMeasureNs980.convex_measure_eq_of_measurable_lem_134 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_step_hyp_16730 hUI
  have h_mem_hyp_3372 : IsConvexMeasureEqPred56 (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) :=
    ConvexMeasureNs980.convex_measure_eq_of_measurable_lem_134 (fun _ : Fin (r + 1) => r) (m + 1) h_step_hyp_16730 hUI
  have hfU : ConvexMeasureNs1216 p (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) := by
    intro i j μ _
    simp only [convexMeasureDef_56, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_eq_hyp_6854 := ConvexMeasureNs1468.convex_measure_eq_lem_1626 S ι hφ (r := r) hU hUI ok hX
  have hk := witt_subspace_eq_lem_1780 S ι hφ hU hUI ok hX hc
  have h_eq_hyp_4394 := (h_eq_hyp_6854.polynomial_rings_iff_lem_330 (wittSubspaceDef_294 (U := U) (m := m) S ι c)).1 hk.1
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 (wittSubspaceDef_294 (U := U) (m := m) S ι c)
    (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 1 ⊞₂ zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) Z 0)
    (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up)
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 (wittSubspaceDef_294 (U := U) (m := m) S ι c) (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 1)
    (zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) Z 0)
  have h_step_hyp_52078 : tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 1) (wittSubspaceDef_294 (U := U) (m := m) S ι c) =
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
    have h := convex_measure_eq_lem_1360 S h_step_hyp_5276 ha IsConvexMeasureExistsPred82 (some 1)
    simpa [IsAbsZmodPropPred8, wittSubspaceDef_294] using h
  have h_step_hyp_40784 : tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) Z 0) (wittSubspaceDef_294 (U := U) (m := m) S ι c) =
      primePrimeDef_12 p (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) := by
    have h := convex_measure_eq_lem_7678 S hUT ha hfU hfc IsConvexMeasureExistsPred82 (u := some 1) (v := some 0)
      (by simp [Node2.IsSubmoduleIffPred])
    simpa [IsAbsZmodPropPred8, wittSubspaceDef_294] using h
  have polynomial_rings_le_lem_1622 : tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) Z 0) (wittSubspaceDef_294 (U := U) (m := m) S ι c) =
      primeSumPrimeDef p (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (convexMeasureDef_830 c U) := by
    have h0 := convex_measure_eq_lem_7518 S h_mem_hyp_3372 (fun _ => rfl) IsConvexMeasureExistsPred82 (some 0)
    have h1 := convex_measure_eq_lem_7518 S h_mem_hyp_3372 (fun _ => rfl) IsConvexMeasureExistsPred82 (some 1)
    have h := convex_measure_eq_lem_1360 S h_mem_hyp_3372 ha IsConvexMeasureExistsPred82 (some 1)
    simp only [IsAbsZmodPropPred8] at h0 h1 h
    rw [h0, ← h1]
    simpa [wittSubspaceDef_294] using h
  have hgr := ConvexMeasureNs980.convex_measure_eq_lem_4992 (p := p) (m + 1) (artinGaloisDef_1432 U) (convexMeasureDef_830 c U)
  have mvpoly_poly_ideal_exists_lem_42 := convex_measure_prop_lem_1746 S ι hφ hU hUI ok hX hc hfc
  rw [convex_measure_eq_lem_500] at h_step_hyp_52078 h_step_hyp_40784 polynomial_rings_le_lem_1622
  rw [mvpoly_poly_ideal_exists_lem_42, convex_measure_eq_lem_500]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034
