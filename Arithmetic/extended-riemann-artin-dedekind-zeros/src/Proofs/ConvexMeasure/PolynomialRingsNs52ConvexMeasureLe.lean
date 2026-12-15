module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ConvexMeasureNs1240DisjointExists40
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.CoreArithmetic.MatrixLinearNs344IntegerCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {k : ℕ}

private theorem convex_measure_le_lem_2442 (R : ℕ) (a b : w.A.M.F) :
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

private theorem convex_measure_prop_lem_242 {J : Finset CombinatoricsGraphNs16} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J) Unit (u.step t)) (t : ℝ) :
    CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F J) Unit ((ConvexMeasureNs2026.convex_measure_eq_lem_3002 R u).step t) := by
  rw [(ConvexMeasureNs2026.convex_measure_eq_lem_1544 R u).1 t, MatrixLinearNs344.convex_measure_eq_lem_3178]
  split_ifs
  · exact CoreArithmeticNs170.ConvexMeasureNs104.top Unit
  · exact hu _
  · exact CoreArithmeticNs170.ConvexMeasureNs104.bot Unit

private theorem convex_measure_prop_of_matrix_det_lem_12 {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1)
    (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : towerBound → Γ} {X : towerBound → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R')
    (hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, ConvexMeasureConeNs2 A (y v)) (hX : ∀ v, ConvexMeasureConeNs2 X (y' v))
    {I I' : Finset CombinatoricsGraphNs16} (hAI : DependsOn A (I : Set CombinatoricsGraphNs16)) (hXI : DependsOn X (I' : Set CombinatoricsGraphNs16))
    (hd : Disjoint I I') :
    dist ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => y v ⊞₂ y' v) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120 p)
        ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ 10 * k := by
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
    have h := convex_measure_le_lem_2442 R (y v) (u v)
    rw [(hy v).convex_measure_eq_lem_3002] at h
    linarith [hu v]
  have h_step_hyp_34558 : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := convex_measure_le_lem_2442 R' (y' v) (u' v)
    rw [(hy' v).convex_measure_eq_lem_3002] at h
    linarith [hu' v]
  set E := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap z R hz with hE
  set E' := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap z' R' hz' with h_exp_le_hyp_114
  set E'' := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => z v ⊞₂ z' v) (R + R') hzs with h_step_hyp_398
  have matrix_linear_le_lem_250 : E''.matrixLinearDef_38.convex_measure_eq_lem_120 p = E.matrixLinearDef_38.convex_measure_eq_lem_120 p ⊞₂ E'.matrixLinearDef_38.convex_measure_eq_lem_120 p :=
    MatrixLinearNs110.convex_measure_eq_of_disjoint_lem_28 w.A E E' E'' J₁ J₂ h_disjoint_hyp_36 (fun v a => convex_measure_prop_lem_242 R (hw₁ v) a)
      (fun v a => convex_measure_prop_lem_242 R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set CoreArithmeticNs834 := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy with h_step_hyp_13630
  set h_eq_hyp_4446 := matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y' R' hy' with h_step_hyp_40900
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

theorem convex_measure_prop_of_matrix_det_lem_14 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1) (hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, submoduleZmodDef_2 v 0 0 * pt.1 + submoduleZmodDef_2 v 0 1 * pt.2 ≠ 0)
    {A : towerBound → Γ} {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R')
    (hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, ConvexMeasureConeNs2 A (y v)) (hX : ∀ v, ConvexMeasureConeNs2 X (y' v)) :
    dist ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => y v ⊞₂ y' v) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := matrix_linear_exists_lem_288.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_log_hyp_334.1
  have h_le_hyp_6646 : DependsOn X (J : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    exact congrArg Prod.snd (matrix_eq_zero_lem_168 h)
  obtain ⟨g₀, I', h_step_hyp_48038, hex⟩ := disjoint_exists_lem_6 J J
  have h_step_hyp_30916 : DependsOn (convex_measure_eq_lem_1760 g₀ X) (I' : Set CombinatoricsGraphNs16) := by
    have h := hex.combinatorics_graph_prop_of_disjoint_lem (J := ∅) (by simp) (Z := X) (by simpa using h_le_hyp_6646)
    simpa using h
  have h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16) := by
    intro ω ω' h
    exact congrArg Prod.fst (matrix_eq_zero_lem_168 h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_step_hyp_48038).1.symm
  have h_mem_hyp_3324 : MatrixLinearNs1134 A := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_log_hyp_334
  have hUY : MatrixLinearNs1134 (convex_measure_eq_lem_1760 g₀ X) := (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_hyp_334).convex_measure_eq_lem_1760 g₀
  have h_le_hyp_12510 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A (convex_measure_eq_lem_1760 g₀ X)) := convex_measure_iff_lem_102.2 ⟨h_mem_hyp_3324, hUY, convex_measure_prop_of_disjoint_lem_2 h_dvd_hyp_154 h_step_hyp_30916 hdisj⟩
  obtain ⟨g, hgA, h_le_hyp_11190⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h_log_hyp_334.1 h_le_hyp_12510.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h_log_hyp_334 h_le_hyp_12510)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, ConvexMeasureConeNs2 (convex_measure_eq_lem_1760 g₀ X) (g • y' v) := fun v => by
    rw [← h_le_hyp_11190]
    exact (hX v).smul g
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y v) R := fun v => Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hy v) g
  have hint' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • y' v) R' := fun v => Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hy' v) g
  have hints : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 (hs v) g
  have prod_prop_lem : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← prod_prop_lem v]
    exact hints v
  have key := convex_measure_prop_of_matrix_det_lem_12 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_dvd_hyp_154 h_step_hyp_30916 hdisj
  have convexMeasureDef_462 : ∀ (u₁ tensorLiouvilleDef_56 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u₁ v) S)
      (h₂ : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (tensorLiouvilleDef_56 v) S), u₁ = tensorLiouvilleDef_56 →
      (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap u₁ S h₁).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap tensorLiouvilleDef_56 S h₂).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ tensorLiouvilleDef_56 S h₁ h₂ e
    subst e
    rfl
  have matrix_linear_le_lem_2338 : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (u v) S)
      (hgu : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g • u v) S),
      (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => g • u v) S hgu).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap u S hu).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    ConvexMeasureNs2026.convex_measure_prop_lem_110 (w.A.act.hom g) (w.A.prop_fld_1460 g Unit) (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap u S hu)
      (matrixDetDef_40 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have CoreArithmeticNs3744 := matrix_linear_le_lem_2338 (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := matrix_linear_le_lem_2338 y' R' hy' hint'
  have PolynomialRingsNs606 := matrix_linear_le_lem_2338 y R hy hint
  have L1 := convexMeasureDef_462 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (prod_prop_lem v).symm)
  have ArtinGaloisNs1838 := convexMeasureDef_462 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans CoreArithmeticNs3744, E2, ArtinGaloisNs1838.symm.trans PolynomialRingsNs606] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toConvexMeasureNs210.convex_measure_eq_lem_4974 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ArtinDedekindLSeries.PolynomialRingsNs52
