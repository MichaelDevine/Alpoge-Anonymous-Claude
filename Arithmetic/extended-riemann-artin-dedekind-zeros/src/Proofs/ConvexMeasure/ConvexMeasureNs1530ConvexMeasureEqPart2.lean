module

public import Proofs.ConvexMeasure.FullAbsSumZmod
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

private theorem convex_measure_eq_lem_5760 {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : towerBound → σ → ZMod (p ^ n)}
    (hF : MatrixLinearNs1134 F) (α : σ) : MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) : AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem convex_measure_prop_of_measurable_lem_60 (n : ℕ) : AnalyticZeroFree.ConvexMeasureNs1910 n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> exact measurable_const
  · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> simp
  · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4; rw [if_neg (by omega)]

theorem convex_measure_lt_lem_280 (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1 := by
  funext j μ
  simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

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
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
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

theorem convex_measure_prop_of_prime_zmod_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (r m k n : ℕ) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun o (i : Fin (m + 1)) => E o ((), i)) :
    primeZmodDef_16 (w := w) r m k n g i₀ kl val_fld_1420 P E =
      core_arithmetic_prop_lem_1546 Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o ((), i)) ⊞₂
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), AnalyticZeroFree.ConvexMeasureNs1910 n (((5 * r - k : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1) := fun _ =>
    combinatorics_graph_eq_lem_3096 (convex_measure_prop_of_measurable_lem_60 n) _
  have hB : ∀ i : Fin (m + 1), AnalyticZeroFree.ConvexMeasureNs1910 n ((5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) := fun i =>
    combinatorics_graph_eq_lem_3096 (convex_measure_prop_lem_356 g hmn i₀ kl val_fld_1420 _) _
  have hsplit : matrixLinearDef_962 r m k n g i₀ kl val_fld_1420 = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1) +
      fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i) := by
    funext i j μ
    simp only [matrixLinearDef_962, Pi.add_apply, Pi.smul_apply, smul_eq_mul, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs <;> simp
  unfold primeZmodDef_16
  rw [dif_pos hP, hsplit, AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 _ hA hB hE]
  congr 1
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  refine convex_measure_eq_lem_5068 fun i _ => ?_
  beta_reduce
  rw [AnalyticZeroFree.Cone.artin_galois_mem_lem_746 _ (convex_measure_prop_of_measurable_lem_60 n) _ (convex_measure_eq_lem_5760 hE i), AnalyticZeroFree.Cone.convex_measure_eq_lem_1766 _ w.matrix_linear_mem_lem_64 le_rfl (convex_measure_eq_lem_5760 hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem convex_measure_prop_of_prime_zmod_lem_24 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (r m k n : ℕ) (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : towerBound → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : MatrixLinearNs1134 fun o (i : Fin (m + 1)) => E o ((), i)) :
    primeZmodDef_16 (w := w) r m k n g i₀ kl val_fld_1420 P E =
      core_arithmetic_prop_lem_1546 Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => E o α) ⊞₂
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [convex_measure_prop_of_prime_zmod_lem_4 r m k n g i₀ kl val_fld_1420 P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := (w.sys P hP).convex_measure_eq_zero_of_zmod_lem_32 (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, h_step_hyp_57356.core_arithmetic_eq_lem_5520 f]
  · rfl
  · intro i _
    have h1 := AnalyticZeroFree.Cone.convex_measure_eq_lem_1766 (w.sys P hP) w.matrix_linear_mem_lem_64 (le_refl n) (convex_measure_eq_lem_5760 hE i)
    have h2 := AnalyticZeroFree.Cone.artin_galois_mem_lem_746 (w.sys P hP) (convex_measure_prop_of_measurable_lem_60 n) ((5 * r - k : ℕ) : ℝ≥0) (convex_measure_eq_lem_5760 hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' (fun o => E o (f i)) =
        primeZmodDef_20 (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (AnalyticZeroFree.Cone.abs_mem_lem_258 _ (combinatorics_graph_eq_lem_3096 (convex_measure_prop_of_measurable_lem_60 n) _))

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
