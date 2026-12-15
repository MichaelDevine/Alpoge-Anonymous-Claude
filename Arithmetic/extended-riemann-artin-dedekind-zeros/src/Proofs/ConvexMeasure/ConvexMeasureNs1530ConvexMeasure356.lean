module

public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1508CombinatoricsGraphEq
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs550

theorem convex_measure_prop_lem_356 (g : CoreArithmeticNs2422) {m n : ℕ} (hmn : m ≤ n) (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 1 m) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.absDef_114 i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem convex_measure_prop_lem_1770 (g : CoreArithmeticNs2422) {m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 1 m) (j : ℕ) (μ : ℝ) :
    MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, h_step_hyp_31552⟩ := hμ
    unfold MatrixLinearNs28.IsSumLePred86
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem h_step_hyp_31552, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.absDef_114 b := fun h => Set.disjoint_left.mp (g.disjoint_le_lem_14 hb) h h_step_hyp_31552
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 α j μ = 0 := by
      unfold MatrixLinearNs28.IsSumLePred86
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.absDef_114 i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end ConvexMeasureNs550

theorem convex_measure_prop_lem_1382 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (g : CoreArithmeticNs2422) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl val_fld_1420 : ℕ) {N₁ : ℕ} [NeZero N₁]
    (WeightedHomogProdStruct : ∀ α : Unit × Fin (m + 1), w.ConvexMeasureNs1206 sc N₁ (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (h_log_ne_zero_hyp : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (WeightedHomogProdStruct α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (fun P E => if h : 7 ≤ (P : ℕ) then AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (ConvexMeasureNs1482.tendstoDef sc 6) ∧
    PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (WeightedHomogProdStruct α).toArtinGaloisNs814.toConvexMeasureNs1988)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), AnalyticZeroFree.ConvexMeasureNs1910 sc.n (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), α.2)) :=
    fun α => ConvexMeasureNs550.convex_measure_prop_lem_356 g hmn i₀ kl val_fld_1420 _
  obtain ⟨h_coeff_eq_hyp_48, log_height_finrank_le_lem_62⟩ := CoreArithmeticNs32.ConvexMeasureNs1508.combinatorics_graph_prop_of_log_card_lem (w := w) (Φ := Unit) (r := m) mvpoly_poly_supp_mem_lem_114 N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), α.2)) hst
    (fun α j μ => ConvexMeasureNs550.convex_measure_prop_lem_1770 g i₀ kl val_fld_1420 _ j μ) WeightedHomogProdStruct hnm hN (fun _ => h_log_ne_zero_hyp)
  refine ⟨?_, log_height_finrank_le_lem_62⟩
  intro X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h_coeff_eq_hyp_48 X hX) le_rfl fun P _ h E hE h_step_hyp_59776 => ?_
  have key : (if h : 7 ≤ (P : ℕ) then AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • CoreArithmeticNs32.primeZmodDef_48 P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold CoreArithmeticNs32.primeZmodDef_48
    split_ifs with h7
    · rw [Finset.univ_unique, convex_measure_mem_lem_64]
      have h_step_hyp_57612 : MatrixLinearNs1134 fun o (l : Fin (m + 1)) => E o ((), l) :=
        MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun l => MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun l => MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [IsAbsZmodPropPred8, zmodZmodDef_46, sumDef_528, Int.cast_zero, matrix_ne_lem_16, Matrix.one_mulVec]
      rw [e0]
      exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P h7) (fun i => hst ((), i)) _ h_step_hyp_57612
    · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  beta_reduce
  rw [key]
  exact h E hE h_step_hyp_59776

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
