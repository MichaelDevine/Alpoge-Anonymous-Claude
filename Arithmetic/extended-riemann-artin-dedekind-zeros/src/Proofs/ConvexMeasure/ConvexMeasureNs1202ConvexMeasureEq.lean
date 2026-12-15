module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs888ExpEq84

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem convex_measure_eq_zero_of_zmod_lem_40 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (hX : MatrixLinearNs1134 (fun ω k => X k ω)) : (w.zmodDef_132 N J X).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmodDef_132 AnalyticZeroFree.CombinatoricsGraphNs232.IsZmodEqPred2
  exact w.convex_measure_eq_zero_lem_772 _ _ fun k _ => (J k.1).mean _ ((convex_measure_iff_lem_316.mp hX).1 k)

theorem log_sqrt_eq_zero_of_prime_lem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (hX : MatrixLinearNs1134 (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.core_arithmetic_eq_lem_2 N t Ω P A X).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (w.core_arithmetic_eq_lem_2 N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs888.zmod_mem_of_prime_lem_2 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hX
  have hc := fun k => ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs888.zmod_eq_zero_of_prime_lem_2 w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.convex_measure_eq_zero_lem_772 _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have h_log_le_hyp_12 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, norm_integral_eq_of_measurable_lem ((if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, h_eq_hyp_9734⟩ := hc k
    have h_le_hyp_1782 := log_card_sum_le_lem_82 (hU k).1 h_eq_hyp_9734
    have h_step_hyp_49376 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := AnalyticZeroFree.log_card_sum_le_lem_20 (hU k).1
    rw [ZMod.card] at h_step_hyp_49376
    have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [convex_measure_eq_lem_5852 hL]; linarith [hq k.1]
    rw [convex_measure_eq_lem_6884, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left val_fld_2760 (sq_nonneg _)
    · simp
  have h_card_hyp_132 : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt h_card_hyp_132, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem exp_le_lem_566 {g : CoreArithmeticNs2422} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (ht : g.CoreArithmeticNs2604 b)
    (h1 : ∀ m μ, b m μ ≤ 1) : sumIntegralDef_12 n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.val_fld_5168
  have val_fld_2826 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have hsub : ∀ i < g.K, g.absDef_114 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
  have matrix_linear_exists_lem_288 : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi h_step_hyp_31552 => hμ (hsub i hi h_step_hyp_31552))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have h_step_hyp_47430 : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => matrix_linear_exists_lem_288 m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, h_step_hyp_47430, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, h_step_hyp_47430,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le val_fld_2826)]
          ring
  unfold sumIntegralDef_12
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem convex_measure_eq_zero_lem_454 {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem = 0) :
    (core_arithmetic_prop_lem_1546 s fun i => c • p i).integrable_integral_eq_of_tendsto_lem = 0 := by
  exact w.artin_galois_eq_zero_lem_582 s (fun _ => c) p hp

theorem mvpoly_poly_eq_lem_1076 (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact AnalyticZeroFree.mvpoly_poly_eq_lem_1076 P n

theorem convex_measure_eq_zero_of_zmod_lem_4 [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) : w.zmodDef_132 N J X = 0 := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.zmodDef_132 AnalyticZeroFree.CombinatoricsGraphNs232.IsZmodEqPred2
  rw [Finset.univ_eq_empty]
  simp only [core_arithmetic_prop_lem_1546, Finset.toList_empty, List.map_nil, List.foldr_nil]

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
