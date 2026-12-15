module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure402
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSumNe8Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs620

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

theorem convex_measure_eq_lem_6038 (ha : ConvexMeasureNs1910 n a) (hE : MatrixLinearNs1134 E) :
    MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (primeZmodDef_20 S n a E) (convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, witt_subspace_eq_zero_lem_174⟩ := ha
  have hp : 3 ≤ p := by have := S.val_fld_5902; omega
  have hγ : ∀ m, CombinatoricsGraphNs812 p (convexMeasureDef_402 p a m) := fun m =>
    ConvexMeasureNs620.measurable_sum_mem_lem ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m i, ConvexMeasureNs1140 p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact ConvexMeasureNs1140.const (p := p) 0
  obtain ⟨MatrixLinearNs2220, h_sum_hyp_130, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE (ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1)
  obtain ⟨h_eq_hyp_3362, -, -, h_witt_le_hyp, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE h_sum_hyp_130
  have h_le_hyp_4416 := (S.abs_prop_lem_10 hE).1
  have h_step_hyp_15468 := CoreArithmeticNs2898.convex_measure_eq_lem_5932 (D := D) hE
  have h_lt_hyp_720 : ∀ m, m < n → S.G (convexMeasureDef_402 p a m) n (m + 1) E ∈ {x | Cone (S.complex_analytic_eq_lem_98 n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have matrix_det_prod_mem_lem : ∀ m, convexMeasureDef_818 D n (low p a m) E ∈ CoreArithmeticNs2898.IsAbsZmodExistsPred D E := fun m => ⟨_, polynomial_rings_le_of_mvpoly_poly_lem_152 m, rfl⟩
  have h_lt_hyp_986 : ∀ k m, m < k → k < n → tensorLiouvilleDef_126 (S.G (convexMeasureDef_402 p a k) n (k + 1) E) (S.G (convexMeasureDef_402 p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * primeIntegralPrimeDef p (convexMeasureDef_402 p a k) (convexMeasureDef_402 p a m) := by
    intro k m artin_galois_eq_lem_782 matrix_linear_eq_lem_14132
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have h_lt_hyp_1618 : ∀ k m, m < k → k < n → tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low p a k) E) (convexMeasureDef_818 D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * primeIntegralPrimeDef p (convexMeasureDef_402 p a k) (convexMeasureDef_402 p a m) := by
    intro k m artin_galois_eq_lem_782 matrix_linear_eq_lem_14132
    rw [(sum_integral_mem_of_zmod_lem_6 (D := D) (polynomial_rings_le_of_mvpoly_poly_lem_152 k) (polynomial_rings_le_of_mvpoly_poly_lem_152 m) 1 hE).2.2]
    have h_abs_hyp_36 : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then primeIntegralPrimeDef p (convexMeasureDef_402 p a k) (convexMeasureDef_402 p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [primeIntegralPrimeDef, ConvexMeasureNs90.convex_measure_eq_lem_2316 D hp]
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W n E)
      (core_arithmetic_prop_lem_1546 (Finset.range k) fun m => S.G (convexMeasureDef_402 p a m) n (m + 1) E)
      (core_arithmetic_prop_lem_1546 (Finset.range k) fun m => convexMeasureDef_818 D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830]; exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W n E) (convexMeasureDef_666 W n MatrixLinearNs2220 E)
          (core_arithmetic_prop_lem_1546 (Finset.range j) fun m => convexMeasureDef_818 D n (low p a m) E) := fun j => by
        rw [CoreArithmeticNs2898.sum_mem_lem_490 (D := D) hE _ fun q i => polynomial_rings_le_of_mvpoly_poly_lem_152 q i]
        exact h_witt_le_hyp _ fun i => by rw [Finset.sum_apply]; exact sum_mem_lem_248 _ fun q => polynomial_rings_le_of_mvpoly_poly_lem_152 q i
      have h_step_hyp_31288 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range k) fun m => convexMeasureDef_818 D n (low p a m) E) (convexMeasureDef_818 D n (low p a k) E) ≤
          tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range k) fun m => S.G (convexMeasureDef_402 p a m) n (m + 1) E) (S.G (convexMeasureDef_402 p a k) n (k + 1) E) := by
        rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 _ _), (abs_sum_lt_lem_8 h_step_hyp_15468 (matrix_det_prod_mem_lem k) k fun i _ => matrix_det_prod_mem_lem i).2,
          (abs_sum_lt_lem_8 h_le_hyp_4416 (h_lt_hyp_720 k (by omega)) k fun i hi => h_lt_hyp_720 i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [h_lt_hyp_1618 k m hm (by omega), h_lt_hyp_986 k m hm (by omega)])
      rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_le_hyp_4416 fun i hi => h_lt_hyp_720 i (by omega),
        CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_step_hyp_15468 fun i _ => matrix_det_prod_mem_lem i]
      have hk' : MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (S.G (convexMeasureDef_402 p a k) n (k + 1) E) (convexMeasureDef_818 D n (low p a k) E) :=
        S.convex_measure_lt_lem_296 (hγ k) (by omega) hE
      exact (convex_measure_le_lem_3902 h_eq_hyp_3362 (hY k) (h_witt_le_hyp _ (polynomial_rings_le_of_mvpoly_poly_lem_152 k)) (ih (by omega)) hk').2 h_step_hyp_31288
  have hsum : (core_arithmetic_prop_lem_1546 (Finset.range n) fun m => convexMeasureDef_818 D n (low p a m) E) =
      convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) E := by
    rw [CoreArithmeticNs2898.sum_mem_lem_490 (D := D) hE _ fun q i => polynomial_rings_le_of_mvpoly_poly_lem_152 q i]
    refine CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact ncard_abs_sum_le_lem_14 hanti witt_subspace_eq_zero_lem_174 hi μ
  rw [← hsum]
  exact key n le_rfl

theorem convex_measure_eq_lem_4126 (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hF : MatrixLinearNs1134 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (ideal_mem_of_mvpoly_poly_lem S n A F).schemes_curves_eq_lem_2 ∧
      ∫ t, t ^ (2 * k) ∂(ideal_mem_of_mvpoly_poly_lem S n A F).schemes_curves_eq_lem_2 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_integral_eq_of_measurable_lem (ideal_mem_of_mvpoly_poly_lem S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.val_fld_5902; omega
  let E : σ → towerBound → ZMod (p ^ n) := fun α ω => F ω α
  have hE : MatrixLinearNs1134 fun ω α => E α ω := hF
  obtain ⟨h_eq_hyp_4118, hind⟩ := convex_measure_iff_lem_316.1 hE
  have h_eq_hyp_4572 : ∀ α i, ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) := fun α i =>
    (ConvexMeasureNs620.measurable_sum_mem_lem ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have h_step_hyp_47996 : ∀ α, MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W n (E α)) (primeZmodDef_20 S n (A α) (E α))
      (convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (E α)) := fun α => convex_measure_eq_lem_6038 S (hA α) (h_eq_hyp_4118 α)
  have hdx := fun α => MatrixLinearExpansionNs.zmodZmodDef_58 (D := D) (h_eq_hyp_4118 α) hp (h_eq_hyp_4572 α) (h_step_hyp_47996 α)
  have hdy := fun α => MatrixLinearExpansionNs.zmodZmodDef_58 (D := D) (h_eq_hyp_4118 α) hp (h_eq_hyp_4572 α)
    (MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 (matrixDerivDef_4 W n (E α)) (convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (E α)))
  have hN := convex_measure_prop_lem_1748 (x := fun α => primeZmodDef_20 S n (A α) (E α))
    (y := fun α => convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (E α)) (V := fun α => matrixDerivDef_4 W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (convex_measure_eq_lem_180 S (hA α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)⟩)
    (fun α => ⟨(convex_measure_eq_lem_2480 (D := D) (j := n) (h_eq_hyp_4572 α)).coreArithmeticDef_824 _ (h_eq_hyp_4118 α),
      (convex_measure_eq_lem_2480 (D := D) (j := n) (h_eq_hyp_4572 α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)⟩)
    (fun α => convex_measure_eq_of_zmod_lem_14 (W := W) (h_eq_hyp_4118 α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) h_step_hyp_47996
  obtain ⟨𝒦, h_step_hyp_13302⟩ := convex_measure_exists_lem_508 D hE
  have hb : ∀ α, ∀ i < n, D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (zmodZmodDef_58 p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    h_step_hyp_13302.zmod_eq_of_measurable_lem_2 (h_eq_hyp_4572 α i) α i hi
  have hY : (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (E α)) =
      D.zmodDef_96 (fun q : σ × Fin n => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A q.1 q.2)) (fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) := by
    have mvpoly_poly_tot_deg_le_lem_206 := convex_measure_eq_lem_6858 h_step_hyp_13302.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A q.1 q.2)) (zmodZmodDef_58 p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at mvpoly_poly_tot_deg_le_lem_206
    unfold ConvexMeasureNs90.zmodDef_96
    rw [mvpoly_poly_tot_deg_le_lem_206]
    refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun α _ => ?_
    exact CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_3778 h_step_hyp_13302.flat (hb α)
  have hU : MatrixLinearNs1134 fun ω (q : σ × Fin n) => (zmodZmodDef_58 p q.2 ∘ E q.1) ω := CoreArithmeticNs2898.combinatorics_graph_lt_lem_636 hE
  have hsub : ConvexMeasureExactNs2 (core_arithmetic_prop_lem_1546 Finset.univ fun α => convexMeasureDef_818 D n (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i)) (E α)) := by
    rw [hY]
    exact ConvexMeasureNs90.abs_eq_lem_466 D (γ := fun q : σ × Fin n => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A q.1 q.2)) (fun q => h_eq_hyp_4572 q.1 q.2)
      (E := fun q : σ × Fin n => zmodZmodDef_58 p q.2 ∘ E q.1) hU hp
  obtain ⟨h_step_hyp_28838, h_step_hyp_16176, -⟩ := hN.schemes_curves_eq_lem_2
  have hk := hsub k
  rw [← h_step_hyp_28838, ← h_step_hyp_16176] at hk
  exact hk

end AnalyticZeroFree.Cone
