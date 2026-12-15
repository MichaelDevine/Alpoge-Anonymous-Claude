module

public import Proofs.ConvexMeasure.FilterZmodZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.FilterMatrixLinearNs1586
public import Proofs.ConvexMeasure.ConvexMeasureNs1576ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureGenNs2GenConvexMeasureMem
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs1702MeasurablePrimeLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt
public import Proofs.CoreArithmetic.AnalyticZeroFreeZmodAbsZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs336

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs856

theorem artin_galois_le_lem_704 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_600 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (s : Finset σ) (u v : σ → X) :
    dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  exact artin_galois_le_lem_704 u v s.toList

theorem convex_measure_le_lem_3416 {A B : towerBound → Prop} (h : ∀ o, A o → B o) : PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem A ≤ PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem B := by
  unfold PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem
  exact measureReal_mono (fun o ho => h o ho)

theorem convex_measure_le_lem_3920 (A B : towerBound → Prop) :
    PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => A o ∨ B o) ≤ PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem A + PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem B := by
  unfold PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem
  rw [Set.ofPred_or]
  exact measureReal_union_le _ _

theorem convex_measure_eq_of_measurable_lem_100 {r n : ℕ} {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    IsConvexMeasureEqPred56 n (t • convexMeasureDef_56 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ArtinDedekindLSeries.ConvexMeasureNs1576.convex_measure_eq_lem_7038]
  refine AnalyticZeroFree.ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 (AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 (measurable_const.indicator h_measurable_hyp_16) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem witt_subspace_le_of_zmod_lem {l N : ℕ} [NeZero N] {Z₁ Z₂ : towerBound → Fin l → ZMod N} (h₁ : Loc Z₁) (h₂ : Loc Z₂) {q : ℝ}
    (hq : PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => Z₁ o ≠ Z₂ o) ≤ q) (norm_le_lem_540 : q ≤ 1 / 2) :
    PlacedTensorLiouville.MatrixLinearNs370.H (fun o => Z₁ o - Z₂ o) ≤ 3 * √q + q * ((l : ℝ) * Real.log N) := by
  have hL : Loc (fun o => Z₁ o - Z₂ o) :=
    (h₁.mvpoly_poly_eq_lem_28 h₂).comp (fun x : (Fin l → ZMod N) × (Fin l → ZMod N) => x.1 - x.2)
  have hF := PlacedTensorLiouville.MatrixLinearNs370.log_card_ne_lem_2 hL 0
  have hp : PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => Z₁ o - Z₂ o ≠ 0) = PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => Z₁ o ≠ Z₂ o) :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => by rw [Ne, sub_eq_zero]
  have hp0 : 0 ≤ PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => Z₁ o ≠ Z₂ o) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_le_lem_3616 _
  have hcard : Real.log (Fintype.card (Fin l → ZMod N)) = (l : ℝ) * Real.log N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have diff_on_diff_exists_lem_8 : 0 ≤ (l : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)
  have h_step_hyp_27254 : Real.binEntropy (PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => Z₁ o ≠ Z₂ o)) ≤ 3 * √q :=
    (AnalyticZeroFree.abs_le_lem_310 hp0 (hq.trans norm_le_lem_540)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by norm_num))
  rw [hp, hcard] at hF
  exact hF.trans (add_le_add h_step_hyp_27254 (mul_le_mul_of_nonneg_right hq diff_on_diff_exists_lem_8))

theorem convex_measure_ne_of_zmod_lem_16 {κ m N : ℕ} {τ₁ τ₂ : ℝ} {R E₁ E₂ : MatrixLinearNs1586 κ m → towerBound → ZMod N}
    (h₁ : ∀ α, PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => E₁ α o ≠ R α o) ≤ τ₁)
    (h₂ : ∀ α, PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => E₂ α o ≠ R α o) ≤ τ₂) (k : Fin κ) :
    PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      ((m : ℝ) + 1) * (τ₁ + τ₂) := by
  have himp : ∀ o, ((fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) →
      ∃ l ∈ (Finset.univ : Finset (Fin (m + 1))), (E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) := by
    intro o h
    by_contra hc
    push Not at hc
    exact h (funext fun l => (hc l (Finset.mem_univ l)).1.trans (hc l (Finset.mem_univ l)).2.symm)
  calc _ ≤ _ := convex_measure_le_lem_3416 himp
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin (m + 1))),
          PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => E₁ (k, l) o ≠ R (k, l) o ∨ E₂ (k, l) o ≠ R (k, l) o) :=
      AnalyticZeroFree.sum_exists_lem_126 _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (m + 1))), (τ₁ + τ₂) :=
      Finset.sum_le_sum fun l _ => (convex_measure_le_lem_3920 _ _).trans (add_le_add (h₁ (k, l)) (h₂ (k, l)))
    _ = ((m : ℝ) + 1) * (τ₁ + τ₂) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end ConvexMeasureNs856

theorem measurable_zmod_le_of_log_prime_lem : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)), (m : ℝ) * Real.log (P : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ϖ : ℝ≥0), 0 < ϖ → ∀ 𝒥 : Set ℝ, MeasurableSet 𝒥 →
    ∀ (τ₁ τ₂ : ℝ), τ₁ ≤ sc.T⁻¹ ^ 80 → τ₂ ≤ sc.T⁻¹ ^ 80 →
    ∀ (V : MatrixLinearNs1586 κ m → towerBound → ℤ) (E₁ E₂ : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ m)), CombinatoricsGraphNs150 τ₁ E₁ V → CombinatoricsGraphNs150 τ₂ E₂ V →
      dist (ϖ⁻¹ • IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
        (ϖ⁻¹ • IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
          ConvexMeasureNs1482.tendstoDef sc 4 / 2 := by
  refine ⟨1, ?_⟩
  intro w sc Θ h_step_hyp_47478 prop_fld_1586 mvpoly_poly_supp_mem_lem_114 κ m _hm h_le_hyp_6188 h_le_hyp_4042 P h7 h_eq_hyp_7688 ϖ hϖ 𝒥 h_measurable_hyp_16 τ₁ τ₂ hτ₁ hτ₂ V E₁ E₂ h_step_hyp_23638 h_step_hyp_29610
  obtain ⟨h_le_hyp_264, -, -⟩ := mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T :=
    le_trans ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_le_hyp_264
  clear h_le_hyp_264
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_8128 : Θ ≤ sc.T := by simpa using prop_fld_1586
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := h_le_hyp_6188.trans h_le_hyp_8128
  have h_le_hyp_8556 : (κ : ℝ) ≤ sc.T := h_le_hyp_4042.trans h_le_hyp_8128
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_log_le_hyp_12 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_log_hyp_228 : (m : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_eq_hyp_7688.trans hrp
  have h_sum_hyp_8 : sc.T⁻¹ ≤ ArtinDedekindLSeries.ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ArtinDedekindLSeries.ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr val_fld_2864
  have h_step_hyp_98 : sc.T * u = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hq : ∀ k : Fin κ, PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) ≠ fun l => E₂ (k, l) o) ≤
      4 * u ^ 79 := by
    intro k
    refine (ConvexMeasureNs856.convex_measure_ne_of_zmod_lem_16 h_step_hyp_23638.2 h_step_hyp_29610.2 k).trans ?_
    calc ((m : ℝ) + 1) * (τ₁ + τ₂) ≤ ((m : ℝ) + 1) * (2 * u ^ 80) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (2 * sc.T) * (2 * u ^ 80) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u ^ 79 := by linear_combination (4 * u ^ 79) * h_step_hyp_98
  have hH : ∀ k : Fin κ,
      √(PlacedTensorLiouville.MatrixLinearNs370.H fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤ u ^ 19 := by
    intro k
    have hU₁ := ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_72 P m h_step_hyp_23638.1 k
    have hU₂ := ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_72 P m h_step_hyp_29610.1 k
    have h_step_hyp_47332 : u ^ 79 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    have h1 := ConvexMeasureNs856.witt_subspace_le_of_zmod_lem hU₁.1 hU₂.1 (hq k) (by linarith)
    have s1 : √(4 * u ^ 79) ≤ 2 * u ^ 39 := by
      rw [show (2 : ℝ) * u ^ 39 = √((2 * u ^ 39) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      apply Real.sqrt_le_sqrt
      have : u ^ 79 ≤ u ^ 78 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      calc 4 * u ^ 79 ≤ 4 * u ^ 78 := by linarith
        _ = (2 * u ^ 39) ^ 2 := by ring
    have h2 : 4 * u ^ 79 * (((m + 1 : ℕ) : ℝ) * Real.log (((P : ℕ) ^ m : ℕ) : ℝ)) ≤ 8 * u ^ 77 := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      calc 4 * u ^ 79 * (((m : ℝ) + 1) * ((m : ℝ) * Real.log ((P : ℕ) : ℝ)))
          ≤ 4 * u ^ 79 * ((2 * sc.T) * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h_log_hyp_228 (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_12)
              (by linarith)) (by positivity)
        _ = 8 * u ^ 77 := by linear_combination (8 * u ^ 77 * (sc.T * u + 1)) * h_step_hyp_98
    have h_le_hyp_13322 : u ^ 39 ≤ u ^ 38 / 100 := by
      have : u ^ 39 = u ^ 38 * u := pow_succ u 38
      rw [this]
      nlinarith [pow_pos hu0 38]
    have h_le_hyp_9396 : u ^ 77 ≤ u ^ 39 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h_step_hyp_7586 := h1.trans (add_le_add le_rfl h2)
    have h_step_hyp_48602 : PlacedTensorLiouville.MatrixLinearNs370.H (fun o => (fun l : Fin (m + 1) => E₁ (k, l) o) - fun l => E₂ (k, l) o) ≤
        (u ^ 19) ^ 2 := by
      have : (u ^ 19) ^ 2 = u ^ 38 := by ring
      rw [this]
      refine h_step_hyp_7586.trans ?_
      linarith [s1, h_le_hyp_13322, h_le_hyp_9396, pow_pos hu0 38]
    calc _ ≤ √((u ^ 19) ^ 2) := Real.sqrt_le_sqrt h_step_hyp_48602
      _ = u ^ 19 := Real.sqrt_sq (by positivity)
  have matrix_linear_ne_zero_lem_686 : ∀ v : Fin 3, ArtinDedekindLSeries.Filter.polynomial_rings_exists_lem_10 v ≤ 1 := by
    intro v
    fin_cases v <;> norm_num [ArtinDedekindLSeries.Filter.polynomial_rings_exists_lem_10, ArtinDedekindLSeries.Filter.A]
  have ht : ∀ v : Fin 3, 5 * ϖ * (ArtinDedekindLSeries.Filter.polynomial_rings_exists_lem_10 v).toNNReal ≤ 5 * ϖ := fun v =>
    mul_le_of_le_one_right (by positivity) (Real.toNNReal_le_one.mpr (matrix_linear_ne_zero_lem_686 v))
  have h_lt_hyp_82 : ∀ t : ℝ≥0, t ≤ 5 * ϖ → ∀ (i : Fin (m + 1)) (μ : ℝ),
      (t • convexMeasureDef_56 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) i 0 μ ≤ 5 * ϖ * m := by
    intro t ht' i μ
    have hγ : 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ ≤ 1 := by
      by_cases h : μ ∈ 𝒥
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ≥0) ≤ m := by exact_mod_cast Nat.sub_le _ _
    have hb : AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ ≤ 1 := by
      simp only [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
      split_ifs
      · exact hγ
      · simp
    rw [ArtinDedekindLSeries.ConvexMeasureNs1576.convex_measure_eq_lem_7038]
    calc ((t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 m (𝒥.indicator fun _ => (1 : ℝ≥0))) 0 μ
        = (t * ((m - (i : ℕ) : ℕ) : ℝ≥0)) * AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 m (𝒥.indicator fun _ => (1 : ℝ≥0)) 0 μ := rfl
      _ ≤ (5 * ϖ) * m * 1 := by gcongr
      _ = 5 * ϖ * m := mul_one _
  have prop_fld_854 : ((ArtinDedekindLSeries.Filter.zmodDef_308 (P : ℕ)).card : ℝ) ≤ 3 := by
    have : (ArtinDedekindLSeries.Filter.zmodDef_308 (P : ℕ)).card ≤ 3 := by
      classical
      unfold ArtinDedekindLSeries.Filter.zmodDef_308
      calc _ ≤ (Finset.univ : Finset (Fin 3)).card := by convert Finset.card_image_le
        _ = 3 := by simp
    exact_mod_cast this
  have key : dist (IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₁ (k, i) o))
      (IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) 𝒥 (fun o (k : Fin κ) (i : Fin (m + 1)) => E₂ (k, i) o)) ≤
        3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19)) := by
    have hc : 0 ≤ (κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) := by positivity
    unfold IsZmodZmodLePred4
    refine (ConvexMeasureNs524.sum_le_of_zmod_lem_40 _ _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))
      fun x _ => ?_).trans ?_
    · refine (ConvexMeasureNs856.sum_le_lem_600 _ _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19) fun k _ => ?_).trans ?_
      · refine (ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_le_of_zmod_lem_76 P h7 m (ConvexMeasureNs856.convex_measure_eq_of_measurable_lem_100 h_measurable_hyp_16 le_rfl _)
          (fun i μ _ => h_lt_hyp_82 _ (ht _) i μ) _ (ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_72 P m h_step_hyp_23638.1 k)
          (ArtinDedekindLSeries.ConvexMeasureGenNs2.convex_measure_eq_of_zmod_lem_72 P m h_step_hyp_29610.1 k)).trans ?_
        exact mul_le_mul_of_nonneg_left (hH k) (by positivity)
      · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right prop_fld_854 hc
  have h_ne_zero_hyp_1776 : (ϖ : ℝ) ≠ 0 := by exact_mod_cast hϖ.ne'
  have zmodDef_48 : ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) =
      60 * (κ : ℝ) * m * u ^ 19 := by
    push_cast
    rw [show (ϖ : ℝ)⁻¹ * (3 * ((κ : ℝ) * (4 * (5 * (ϖ : ℝ) * m) * u ^ 19))) =
      ((ϖ : ℝ)⁻¹ * ϖ) * (60 * (κ : ℝ) * m * u ^ 19) by ring, inv_mul_cancel₀ h_ne_zero_hyp_1776, one_mul]
  have h_step_hyp_11482 : 60 * (κ : ℝ) * m * u ^ 19 ≤ 60 * u ^ 17 := by
    have artin_galois_eq_lem_8704 : (κ : ℝ) * m ≤ sc.T * sc.T := mul_le_mul h_le_hyp_8556 h_le_hyp_7224 (by positivity) (by linarith)
    calc 60 * (κ : ℝ) * m * u ^ 19 = 60 * ((κ : ℝ) * m) * u ^ 19 := by ring
      _ ≤ 60 * (sc.T * sc.T) * u ^ 19 := by gcongr
      _ = 60 * u ^ 17 := by linear_combination (60 * u ^ 17 * (sc.T * u + 1)) * h_step_hyp_98
  have h_sum_hyp_234 : 60 * u ^ 17 ≤ u / 2 := by
    have h_norm_lt_hyp_22 : u ^ 16 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
    calc 60 * u ^ 17 = 60 * (u * u ^ 16) := by ring
      _ ≤ 60 * (u * u ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_norm_lt_hyp_22 hu0.le) (by norm_num)
      _ ≤ 60 * (u * (1 / 10000)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu0.le) (by norm_num)
      _ ≤ u / 2 := by linarith
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  calc ((ϖ⁻¹ : ℝ≥0) : ℝ) * dist _ _ ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * (3 * ((κ : ℝ) * (4 * ((5 * ϖ * m : ℝ≥0) : ℝ) * u ^ 19))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 60 * (κ : ℝ) * m * u ^ 19 := zmodDef_48
    _ ≤ 60 * u ^ 17 := h_step_hyp_11482
    _ ≤ u / 2 := h_sum_hyp_234
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 4 / 2 := by linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs336
