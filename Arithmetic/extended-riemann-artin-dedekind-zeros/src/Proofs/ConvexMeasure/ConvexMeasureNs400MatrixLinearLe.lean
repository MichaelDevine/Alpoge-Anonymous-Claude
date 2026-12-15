module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1240DisjointExists40
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.MatrixLinearNs344IntegerCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs400

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem matrix_linear_le_lem_1604 (R : ℕ) (a b : w.A.M.F) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R a) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (mass_2 (w.A.M.Sub Unit)) = 1 := by rw [convex_measure_eq_lem_2252]; simp
  have ha := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (a.convex_measure_le_lem_8 (R : ℝ≥0))
  have hb := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (b.convex_measure_le_lem_8 (R : ℝ≥0))
  have hc : dist (a.convex_measure_le_lem_8 (R : ℝ≥0)) (b.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ dist a b := by
    simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold ConvexMeasureNs2026.convex_measure_eq_lem_3002
  refine (dist_triangle4 _ (a.convex_measure_le_lem_8 (R : ℝ≥0)) (b.convex_measure_le_lem_8 (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.convex_measure_le_lem_8 (R : ℝ≥0))]
  linarith

theorem convex_measure_prop_lem_934 {J : Finset CombinatoricsGraphNs16} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J) Unit (u.step t)) (t : ℝ) :
    CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J) Unit ((ConvexMeasureNs2026.convex_measure_eq_lem_3002 R u).step t) := by
  rw [(ConvexMeasureNs2026.convex_measure_eq_lem_1544 R u).1 t, MatrixLinearNs344.convex_measure_eq_lem_3178]
  split_ifs
  · exact CoreArithmeticNs170.ConvexMeasureNs104.top Unit
  · exact hu _
  · exact CoreArithmeticNs170.ConvexMeasureNs104.bot Unit

theorem convex_measure_prop_of_inj_lem_28 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) {A : towerBound → Γ} {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R')
    (hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, ConvexMeasureConeNs2 A (y v)) (hX : ∀ v, ConvexMeasureConeNs2 X (y' v)) {I I' : Finset CombinatoricsGraphNs16}
    (hAI : DependsOn A (I : Set CombinatoricsGraphNs16)) (hXI : DependsOn X (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') :
    dist ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y R hy).matrixLinearDef_38.convex_measure_eq_lem_120
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hyI : ∀ v, ConvexMeasureConeNs26 I (y v) := fun v => (hA v).convex_measure_prop_lem_1182 hAI
  have h_step_hyp_19712 : ∀ v, ConvexMeasureConeNs26 I' (y' v) := fun v => (hX v).convex_measure_prop_lem_1182 hXI
  choose J u hu matrix_eq_zero_lem_168 hw using fun v =>
    ConvexMeasureNs1240.disjoint_exists_lem_40 (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    ConvexMeasureNs1240.disjoint_exists_lem_40 (w := w) (A := I ∪ J₁) (h_step_hyp_19712 v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with h_le_hyp_5118
  have h_mem_hyp_2580 : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn h_step_hyp_56662
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (matrix_eq_zero_lem_168 v) core_arithmetic_eq_lem_15176 (Finset.mem_sdiff.2 ⟨h_step_hyp_56662, Finset.disjoint_right.1 hd h_step_hyp_56662⟩)
  have h_disjoint_hyp_36 : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) core_arithmetic_eq_lem_15176
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, h_mem_hyp_2580 n hn⟩)
  have hw₁ : ∀ v t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J₁) Unit ((u v).step t) := fun v t =>
    CoreArithmeticNs170.ConvexMeasureNs104.mono (fun U hU => CoreArithmeticNs170.ConvexMeasureNs104.gen (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    CoreArithmeticNs170.ConvexMeasureNs104.mono (fun U hU => CoreArithmeticNs170.ConvexMeasureNs104.gen (disjoint_mem_lem_4 (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (u v) with h_step_hyp_18292
  set z' : Fin k → w.A.M.F := fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (u' v) with h_step_hyp_34836
  have hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R := fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R (u v)
  have hz' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z' v) R' := fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' (u' v)
  have hzs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have h_norm_lt_hyp_44 : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := matrix_linear_le_lem_1604 R (y v) (u v)
    rw [(hy v).convex_measure_eq_lem_3002] at h
    linarith [hu v]
  have h_step_hyp_34558 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := matrix_linear_le_lem_1604 R' (y' v) (u' v)
    rw [(hy' v).convex_measure_eq_lem_3002] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with h_step_hyp_616
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := matrix_linear_exists_lem_288.1
    rw [e1, e2] at this
    simp at this
  set E := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) z R hz with hE
  set E' := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) z' R' hz' with h_exp_le_hyp_114
  set E'' := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with h_step_hyp_398
  have matrix_linear_le_lem_250 : E''.matrixLinearDef_38.convex_measure_eq_lem_120 p = E.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ E'.matrixLinearDef_38.convex_measure_eq_lem_120 p :=
    MatrixLinearNs110.convex_measure_eq_of_disjoint_lem_28 w.A E E' E'' J₁ J₂ h_disjoint_hyp_36 (fun v a => convex_measure_prop_lem_934 R (hw₁ v) a)
      (fun v a => convex_measure_prop_lem_934 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set CoreArithmeticNs834 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y R hy with h_step_hyp_13630
  set h_eq_hyp_4446 := matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y' R' hy' with h_step_hyp_40900
  have h1 : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (E''.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * (9 / 2) := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [CoreArithmeticNs3666.convex_measure_eq_lem_7224 (y v) (y' v) (z v) (z' v), h_norm_lt_hyp_44 v, h_step_hyp_34558 v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) (CoreArithmeticNs834.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * (9 / 4) := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 E CoreArithmeticNs834 rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (CoreArithmeticNs834.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact h_norm_lt_hyp_44 v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.matrixLinearDef_38.convex_measure_eq_lem_120 p) (h_eq_hyp_4446.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ k * (9 / 4) := by
    refine (ConvexMeasureNs2026.sum_le_lem_754 E' h_eq_hyp_4446 rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (h_eq_hyp_4446.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact h_step_hyp_34558 v
      _ = k * (9 / 4) := by simp
  have h4 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) (E'.matrixLinearDef_38.convex_measure_eq_lem_120 p) (CoreArithmeticNs834.matrixLinearDef_38.convex_measure_eq_lem_120 p) (h_eq_hyp_4446.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h5 := dist_triangle (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (E''.matrixLinearDef_38.convex_measure_eq_lem_120 p) (CoreArithmeticNs834.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ h_eq_hyp_4446.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  rw [matrix_linear_le_lem_250] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (CoreArithmeticNs834.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ h_eq_hyp_4446.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ 10 * k
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs400
