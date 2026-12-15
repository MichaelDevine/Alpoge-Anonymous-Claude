module

public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.MatrixLinear.MatrixLinearNs2420PolyCoeffEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034.ConvexMeasureNs986
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

namespace ConvexMeasureNs592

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

theorem convex_measure_lt_lem_348 (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    convexMeasureDef_830 y U + convexMeasureDef_56 r n (artinGaloisDef_1432 U) ∘ Fin.rev = convexMeasureDef_830 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [convexMeasureDef_830, convexMeasureDef_56, Pi.add_apply, Function.comp_apply, Pi.smul_apply, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem convex_measure_lt_lem_172 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : IsConvexMeasureEqZeroPred4 n y) :
    IsConvexMeasureEqZeroPred4 n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem convex_measure_lt_lem_234 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : IsConvexMeasureEqZeroPred4 n y) (hgy : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U)) :
    IsConvexMeasureLePred114 p (convexMeasureDef_830 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * artinGaloisDef_1432 U μ
          = y i.castSucc j * artinGaloisDef_1432 U μ + ((i : ℕ) : ℝ≥0) * artinGaloisDef_1432 U μ := by ring
      _ ≤ (y i.succ j * artinGaloisDef_1432 U μ + artinGaloisDef_1432 U μ) + ((i : ℕ) : ℝ≥0) * artinGaloisDef_1432 U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * artinGaloisDef_1432 U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end ConvexMeasureNs592

theorem convex_measure_eq_lem_4998 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y)
    (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U)) (hgy : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U)) :
    zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) ⊞₂
        zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 =
      zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 1 ⊞₂
        zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 := by
  classical
  set Z : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := ConvexMeasureNs592.core_arithmetic_eq_lem_14764 ι
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have h_step_hyp_5276 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy h_step_hyp_16730 hUI
  have hUT : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) :=
    ConvexMeasureNs592.convex_measure_eq_of_measurable_lem_134 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_step_hyp_16730 hUI
  have hfU : ConvexMeasureNs1216 p (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) := by
    intro i j μ _
    simp only [convexMeasureDef_56, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_step_hyp_30690 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have h_step_hyp_57628 : IsConvexMeasureEqPred56 (m + 1) (convexMeasureDef_830 y U ∘ Fin.rev) := fun i => h_step_hyp_5276 (Fin.rev i)
  have h_step_hyp_9888 := ConvexMeasureNs592.convex_measure_lt_lem_348 y (m + 1) U
  have h_le_hyp_12414 := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 (ConvexMeasureNs592.convex_measure_lt_lem_172 hy) h_step_hyp_16730 hUI
  have core_arithmetic_eq_lem_22782 : IsConvexMeasureLePred114 p _ := ConvexMeasureNs592.convex_measure_lt_lem_234 hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_step_hyp_18556, hT₂, h_step_hyp_39290⟩ :=
    MatrixLinearNs2420.matrix_det_eq_lem_364 (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have h_eq_hyp_8466 : MatrixLinearNs1134 fun ω => C *ᵥ Z ω := MatrixLinearNs532.matrix_linear_eq_of_matrix_det_lem_130 IsConvexMeasureExistsPred82 hC
  have h_eq_hyp_8990 : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, matrix_ne_lem_16]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have h_le_hyp_66 : (fun ω => sumDef_528 ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [sumDef_528]
  have h_mem_hyp_1264 : (fun ω => sumDef_528 ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [sumDef_528, matrix_ne_lem_16]
  have hL : zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) Z ⊞₂ zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) Z 0 =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S (m + 1) (convexMeasureDef_830 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold zmodDef_228 zmodZmodDef_46
    rw [h_mem_hyp_1264, MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_80 (S := S) h_step_hyp_57628 IsConvexMeasureExistsPred82, MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_80 (S := S) hUT IsConvexMeasureExistsPred82,
      show (convexMeasureDef_830 y U ∘ Fin.rev) ∘ Fin.rev = convexMeasureDef_830 y U by funext i; simp,
      ← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 (S := S) h_step_hyp_5276 h_step_hyp_30690 (MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_82 IsConvexMeasureExistsPred82), h_step_hyp_9888, h_eq_hyp_8990]
    exact convex_measure_eq_of_matrix_zmod_lem_6 (S := S) h_le_hyp_12414 core_arithmetic_eq_lem_22782 hT₂ h_step_hyp_39290 h_eq_hyp_8466
  have hR : zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) Z 1 ⊞₂ zmodZmodDef_46 S (m + 1) (convexMeasureDef_56 r (m + 1) (artinGaloisDef_1432 U)) Z 0 =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S (m + 1) (convexMeasureDef_830 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold zmodZmodDef_46
    rw [h_mem_hyp_1264, MatrixLinearNs532.matrix_linear_eq_of_zmod_lem_80 (S := S) hUT IsConvexMeasureExistsPred82, h_eq_hyp_8990,
      convex_measure_eq_of_matrix_zmod_lem_6 (S := S) h_step_hyp_30690 (MatrixLinearNs532.prime_eq_lem_48 hfU) hT₂ h_step_hyp_39290 h_eq_hyp_8466, h_le_hyp_66,
      convex_measure_eq_of_matrix_zmod_lem_8 (S := S) h_step_hyp_5276 hfy hT₁ h_step_hyp_18556 h_eq_hyp_8466, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 (S := S) h_step_hyp_5276 h_step_hyp_30690 h_eq_hyp_8466, h_step_hyp_9888]
  rw [hL, hR]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1034.ConvexMeasureNs986
