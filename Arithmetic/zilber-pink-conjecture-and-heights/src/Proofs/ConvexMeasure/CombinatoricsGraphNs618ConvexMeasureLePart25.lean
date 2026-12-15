module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SplitZmodZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs2046ConvexMeasureEqPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

theorem ConvexMeasureNs10.convex_measure_le_of_prime_sum_lem (ω : ConvexMeasureNs10) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {B K : ℝ}
    (hK : 0 < K) (hB : ∑ P ∈ ω.S, ω.w P * f P ≤ B) : ω.ConvexMeasureNs2124 (B / K) fun P => f P ≤ K := by
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [Finset.sum_filter]
  refine (Finset.sum_le_sum (g := fun P => ω.w P * f P / K) fun P _ => ?_).trans ?_
  · by_cases h : f P ≤ K
    · simp only [h, not_true_eq_false, if_false]
      exact div_nonneg (mul_nonneg (ω.nonneg P) (hf P)) hK.le
    · simp only [h, not_false_eq_true, if_true]
      rw [le_div_iff₀ hK]
      exact mul_le_mul_of_nonneg_left (not_le.mp h).le (ω.nonneg P)
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hB hK.le

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_prop_of_zmod_lem_206 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun o α => X α o) (α : σ) : MatrixLinearNs1134 (X α) := by
  exact (convex_measure_iff_lem_316.mp hX).1 α

theorem zmod_ne_of_prime_lem_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → ZMod (q α)}
    (hX : MatrixLinearNs1134 fun o α => X α o) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ E : σ → towerBound → ZMod m, MatrixLinearNs1134 (fun o α => E α o) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (X α)) o) ≤ (m : ℝ) / q α := by
  have IsConvexMeasureExistsPred82 : Loc (fun _ : towerBound => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : towerBound => ()) := by
    refine ⟨hX.1, IsConvexMeasureExistsPred82, fun c z => ?_⟩
    cases z
    simp [card_abs_prod_le_lem]
  obtain ⟨E, Q, h_le_hyp_1350, -, hpr⟩ := zmod_exists_lem_30 hX IsConvexMeasureExistsPred82 hind hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have h_step_hyp_48842 : CoreArithmeticNs118 (fun (x : (α : σ) → ZMod m × Fin (q α / m)) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod m × Fin (q α / m) // (fun α => (x α).1) = c} ≃
          ((α : σ) → Fin (q α / m)) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact h_le_hyp_1350.comp h_step_hyp_48842
  · refine le_trans ?_ (hpr α)
    unfold card_abs_prod_le_lem
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206] at heq ⊢
    rw [heq]
    push_cast
    simp

theorem Cone.log_le_of_prime_lem_30 (p n : ℕ) [Fact p.Prime] {A B : ℕ → ℝ → ℝ≥0} (hA : ∀ m μ, A m μ ≤ 1)
    (hB : ∀ m μ, B m μ ≤ 1) : Cone.finrankSubmoduleLogDef p n A B ≤ n * Real.log p := by
  unfold Cone.finrankSubmoduleLogDef
  have diff_on_diff_exists_lem_8 : (zmodDef_38 p).real Set.univ = Real.log p := by
    have h := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.measurable_log_eq_lem (p := p)
    have h1 : (zmodDef_38 p) Set.univ = ((zmodDef_38 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    have combinatorics_graph_ne_zero_lem_98 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    rw [Measure.real, h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp [combinatorics_graph_ne_zero_lem_98]
  have hfin : IsFiniteMeasure (zmodDef_38 p) := by
    constructor
    have h := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.measurable_log_eq_lem (p := p)
    have h1 : (zmodDef_38 p) Set.univ = ((zmodDef_38 p).map Real.log) Set.univ := by
      rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
    rw [h1, h, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  have h_abs_hyp_36 : ∀ i, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i)) ≤ Real.log p := fun i => by
    unfold primeIntegralPrimeDef_4
    have hle : ∀ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i) μ) ^ 2 ≤ 1 := fun μ => by
      have ha : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i) μ : ℝ) ≤ 1 := by
        unfold AnalyticZeroFree.core_arithmetic_prop_lem_2; by_cases hm : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hA i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have hb : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i) μ : ℝ) ≤ 1 := by
        unfold AnalyticZeroFree.core_arithmetic_prop_lem_2; by_cases hm : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
        · rw [Set.indicator_of_mem hm]; exact_mod_cast hB i μ
        · rw [Set.indicator_of_notMem hm]; simp
      have ha0 : (0 : ℝ) ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i) μ := NNReal.coe_nonneg _
      have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i) μ := NNReal.coe_nonneg _
      nlinarith
    by_cases hint : Integrable (fun μ => ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i) μ) ^ 2) (zmodDef_38 p)
    · calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i) μ) ^ 2 ∂zmodDef_38 p ≤ ∫ _μ, (1 : ℝ) ∂zmodDef_38 p :=
            integral_mono hint (integrable_const 1) hle
        _ = Real.log p := by rw [integral_const, smul_eq_mul, mul_one, diff_on_diff_exists_lem_8]
    · rw [integral_undef hint]
      exact Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  calc ∑ i ∈ Finset.range n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (B i)) ≤ ∑ _i ∈ Finset.range n, Real.log p :=
        Finset.sum_le_sum fun i _ => h_abs_hyp_36 i
    _ = n * Real.log p := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem CombinatoricsGraphNs232.sum_eq_of_prime_zmod_lem_2 (w : CombinatoricsGraphNs232) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) (hB : ∀ α, ConvexMeasureNs1910 n (B α))
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    dist (w.ideal_mem_of_mvpoly_poly_lem P n A E) (w.ideal_mem_of_mvpoly_poly_lem P n B E) ^ 2 = ∑ α, Cone.finrankSubmoduleLogDef (P : ℕ) n (A α) (B α) := by
  have h_ncard_lt_hyp : ∀ C : σ → ℕ → ℝ → ℝ≥0, w.ideal_mem_of_mvpoly_poly_lem P n C E =
      (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n C fun o α => E α o) := fun C => by
    unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem
    simp only [CombinatoricsGraphNs232.cone_2, dif_pos hP]
    exact (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs2046.convex_measure_eq_lem_2378 _ _ _ _).symm
  rw [h_ncard_lt_hyp A, h_ncard_lt_hyp B, (w.core P).convex_measure_eq_lem_1636.dist_eq]
  exact Cone.sum_eq_lem_2412 (w.sys P hP) hA hB hE

end AnalyticZeroFree
