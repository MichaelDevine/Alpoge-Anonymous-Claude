module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.CoreArithmetic.ConvexMeasureNs922LogLe1206
public import Proofs.ConvexMeasure.ConvexMeasureNs1530ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1176ConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs1280

theorem convex_measure_prop_lem_1088 (g : CoreArithmeticNs2422) {m : ℕ} (i₀ kl val_fld_1420 : ℕ) (hK : i₀ + val_fld_1420 ≤ g.K) (α : MatrixLinearNs1586 1 m) :
    g.CoreArithmeticNs2604 (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.convex_measure_lt_lem_194 h' hμ)),
        Set.indicator_of_notMem (fun h' => h (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.convex_measure_lt_lem_194 h' hμ'))]
  · unfold MatrixLinearNs28.IsSumLePred86
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem (hμ i (by have := (Finset.mem_Ico.1 hi).2; omega)), mul_zero]

theorem convex_measure_prop_lem_1770 (g : CoreArithmeticNs2422) {m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 1 m) (j : ℕ) (μ : ℝ) :
    MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl val_fld_1420 α j μ ≤ 1 := by
  unfold MatrixLinearNs28.IsSumLePred86
  have hc : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hex : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      exact hc i
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun h => hb (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.convex_measure_lt_lem_194 h hμ)), mul_zero]
    · intro h
      exact absurd hi h
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact zero_le_one

theorem log_exp_abs_le_lem_6 (Y : ℝ) (n : ℕ) (hn : 1 ≤ n) : Y ^ n ≤ Real.exp (n * Real.log Y) := by
  rcases eq_or_ne Y 0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact (Real.exp_pos _).le
  · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
      _ = Real.exp (n * Real.log Y) := by
        rw [← Real.log_abs, ← Real.exp_log (pow_pos (abs_pos.2 h) n), Real.log_pow]

end ConvexMeasureNs1280

set_option maxHeartbeats 800000 in
theorem absDef_170 (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce D : ℕ, ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ kl : ℕ), kl ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (q q' N₁ R : ℕ) (_ : NeZero q) (_ : NeZero q') (_ : NeZero N₁) (_ : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f))
      (_ : ∀ α : Unit × Fin (m + 1), w.ConvexMeasureNs1206 sc N₁ (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Θ ^ ((D : ℝ) * Θ) ≤ N₁ ∧ (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      Real.log q ≤ (D + c₂) * Θ ^ 3 ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ ∧
      (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 3 := by
  refine ⟨0, fun ce D => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 h_step_hyp_10084 ce
  refine ⟨cF + D + 22, fun c hc => ?_⟩
  intro w sc g h_step_hyp_6722 hW hG h_step_hyp_56632 _ he Θ r m k hm artin_galois_eq_lem_782 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_mem_hyp_3552 _ ϖ i₀ kl _ hK hϖ f matrix_eq_lem_224 hft
  have h_le_hyp_7092 : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_hyp_56632.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have hB1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hB0 : 0 < g.β * sc.T := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have := Real.log_le_log val_fld_2864 (le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972)
    linarith
  have hτ : g.β⁻¹ ≤ sc.τ := h_step_hyp_6722.1.2
  have h_le_hyp_8702 : 0 < sc.τ := lt_of_lt_of_le (inv_pos.2 h_ne_zero_hyp_1696) hτ
  have h_step_hyp_38728 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ h_le_hyp_8702 h_ne_zero_hyp_1696).2 hτ
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_log_le_hyp_806 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_le_hyp_6660).trans (by linarith)
  have h_le_hyp_14926 : Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_2042 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h_le_hyp_14100 : (0 : ℝ) ≤ cF := Nat.cast_nonneg cF
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have eB : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hB0]
    exact Real.exp_le_exp.2 h_mem_hyp_3552
  have eT : sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log val_fld_2864]
    exact Real.exp_le_exp.2 h_log_height_hyp_12
  have zmodDef_270 : sc.Y ^ sc.n ≤ Real.exp Θ :=
    (ConvexMeasureNs1280.log_exp_abs_le_lem_6 _ _ sc.core_arithmetic_le_lem_838).trans (Real.exp_le_exp.2 h_le_hyp_15186)
  have h_le_hyp_374 : 1 ≤ Θ ^ ((D : ℝ) * Θ) := Real.one_le_rpow h_le_hyp_10286 (mul_nonneg hD0 h_le_hyp_6660.le)
  have h_le_hyp_6236 : (D : ℝ) * Θ ^ 2 ≤ ((D : ℝ) + cF + 2) * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have coreArithmeticDef_660 : Θ ^ ((D : ℝ) * Θ) ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    rw [Real.rpow_def_of_pos h_le_hyp_6660]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h_log_le_hyp_806 (mul_nonneg hD0 h_le_hyp_6660.le)
    linarith
  have h_exp_le_hyp_116 : (g.β * sc.T) ^ cF ≤ Real.exp (cF * Θ) := by
    calc (g.β * sc.T) ^ cF ≤ Real.exp Θ ^ cF := pow_le_pow_left₀ hB0.le eB cF
      _ = Real.exp (cF * Θ) := (Real.exp_nat_mul Θ cF).symm
  have eA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 := mul_le_mul zmodDef_270 h_exp_le_hyp_116 (pow_nonneg hB0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left h_le_hyp_14926 h_le_hyp_14100
    nlinarith
  have eZ : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ 10 * Real.exp Θ * sc.T :=
      mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
    have h2 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp Θ * sc.T / sc.τ := div_le_div_of_nonneg_right h1 h_le_hyp_8702.le
    have h3 : 10 * Real.exp Θ * sc.T / sc.τ ≤ 10 * Real.exp Θ * (sc.T * g.β) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_hyp_38728 val_fld_2864.le) (by positivity)
    have h4 : sc.T * g.β ≤ Real.exp Θ := by linarith
    have h5 : Real.exp Θ * Real.exp Θ ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg Θ])
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos Θ).le]
  have val_fld_2826 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := Real.one_le_exp (by positivity)
  have h_step_hyp_336 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := one_le_mul_of_one_le_of_one_le val_fld_2826 val_fld_2826
  have hM1 : 1 ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := le_trans h_le_hyp_374 (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_le_hyp_1182 : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) :=
    max_le (max_le (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)]) (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)])) eZ
  set N₁ : ℕ := ⌈max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)⌉₊ with hN₁
  have hMN : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ N₁ := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans hM1 hMN
  have h_le_hyp_6676 : (N₁ : ℝ) ≤ 2 * max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) by linarith)
    linarith
  set q' : ℕ := ⌈(N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ)⌉₊ with hq'
  have h_le_hyp_6428 : (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' := Nat.le_ceil _
  have h_le_hyp_4052 : (N₁ : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) := le_mul_of_one_le_right (by linarith) h_le_hyp_374
  have h_exp_le_hyp_138 : (q' : ℝ) ≤ 40 * (Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2)) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) by linarith)
    have h2 := mul_le_mul (show (N₁ : ℝ) ≤ 20 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) by linarith) coreArithmeticDef_660 (by linarith) (by positivity)
    linarith
  set q : ℕ := ⌈(q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10⌉₊ with hq
  have h_step_hyp_25678 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q := Nat.le_ceil _
  have h_le_hyp_8922 : (q' : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have h4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h3 h2
    have := le_mul_of_one_le_right (Nat.cast_nonneg q' : (0 : ℝ) ≤ q') h4
    linarith
  have h_le_hyp_10274 : (q : ℝ) ≤ 2 * ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 by linarith)
    linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by linarith
  have h_le_hyp_10526 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))]
  have h_dvd_hyp_224 : (N₁ : ℝ) ≤ q := by linarith
  have h_step_hyp_32546 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have f1 : (3 : ℝ) ^ r ≤ Real.exp 2 ^ r := pow_le_pow_left₀ (by norm_num) h_step_hyp_32546 r
  have f2 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have linear_recurrence_eq_lem_228 : sc.T ^ 10 ≤ Real.exp Θ ^ 10 := pow_le_pow_left₀ val_fld_2864.le eT 10
  have m1 := mul_le_mul h_exp_le_hyp_138 f1 (by positivity) (by positivity)
  have log_sum_prod_exists_lem := mul_le_mul m1 f2 (by positivity) (by positivity)
  have abelian_heights_eq_lem_2914 := mul_le_mul log_sum_prod_exists_lem linear_recurrence_eq_lem_228 (by positivity) (by positivity)
  have hXe : Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 = Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have h80 : (80 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have h_step_hyp_14030 : (q : ℝ) ≤ Real.exp (7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ)) := by
    rw [Real.exp_add, ← hXe]
    have := mul_le_mul_of_nonneg_right h80 (show 0 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 by positivity)
    linarith
  have h_log_hyp_70 : Real.log q ≤ 7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    have := Real.log_le_log (by linarith) h_step_hyp_14030
    rwa [Real.log_exp] at this
  push_cast at h_log_hyp_70
  have h_log_le_hyp_954 : Real.log q ≤ ((D : ℝ) + (cF + D + 22 : ℕ)) * Θ ^ 3 := by
    push_cast
    have a1 := mul_le_mul_of_nonneg_left h_le_hyp_2042 hD0
    have a2 := mul_le_mul_of_nonneg_left h_le_hyp_2042 h_le_hyp_14100
    have a3 := mul_nonneg hD0 (sq_nonneg Θ)
    have polynomial_rings_le_lem_1128 := mul_nonneg h_le_hyp_14100 (sq_nonneg Θ)
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ c := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (c - 3)
    have hcast : ((c - 3 : ℕ) : ℝ) = (c : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, show 1 + (Θ - 1) = Θ by ring] at hb
    have h_step_hyp_53004 := mul_le_mul_of_nonneg_left (show (99 : ℝ) ≤ Θ - 1 by linarith) (show (0 : ℝ) ≤ (c : ℝ) - 3 by linarith)
    have h_le_hyp_8246 : (2 * c : ℝ) ≤ Θ ^ (c - 3) := by linarith
    calc (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ (c - 3) * Θ ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_8246 (pow_nonneg h_le_hyp_6660.le 3)
      _ = Θ ^ c := by rw [← pow_add]; congr 1; omega
  have h_log_le_hyp_764 : Real.log q ≤ sc.T := by
    have h1 : ((D : ℝ) + (cF + D + 22 : ℕ)) ≤ 2 * c := by
      have : D + (cF + D + 22) ≤ 2 * c := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_le_hyp_6660.le 3)
    linarith
  have h_log_le_hyp_632 : Real.log N₁ ≤ sc.T := le_trans (Real.log_le_log (by linarith) h_dvd_hyp_224) h_log_le_hyp_764
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q)).ne'
  have h_ne_zero_hyp_1986 : q' ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q')).ne'
  have val_fld_4070 : N₁ ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < N₁)).ne'
  haveI : NeZero q := ⟨polynomial_rings_eq_lem_1442⟩
  haveI : NeZero N₁ := ⟨val_fld_4070⟩
  have h_le_hyp_2188 : ArtinGaloisNs1314 cF sc g sc.T := ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922.combinatorics_graph_prop_lem_716 (by omega) hW
  have h_le_hyp_14450 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hB1 (by omega)) hG
  obtain ⟨J₁⟩ := hF w sc g h_le_hyp_2188 h_le_hyp_14450 he hτ (IsSumLtPred18 g f) q (ArtinDedekindLSeries.ConvexMeasureNs828.convex_measure_lt_lem_14 g f matrix_eq_lem_224)
    (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.convex_measure_eq_lem_5792 g f) (ArtinDedekindLSeries.Full.ConvexMeasureNs1176.prime_ne_zero_lem_22 g f) h_le_hyp_10526 h_log_le_hyp_764
  have h_le_hyp_5118 : ∀ α : Unit × Fin (m + 1),
      Nonempty (w.ConvexMeasureNs1206 sc N₁ (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))) := fun α =>
    hF w sc g h_le_hyp_2188 h_le_hyp_14450 he hτ _ N₁ (convex_measure_prop_lem_356 g (by omega) i₀ kl _ _) (ConvexMeasureNs1280.convex_measure_prop_lem_1088 g i₀ kl _ hK _)
      (ConvexMeasureNs1280.convex_measure_prop_lem_1770 g i₀ kl _ _) (by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))])
      h_log_le_hyp_632
  have matrix_linear_eq_lem_5150 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ g.val_fld_6058.le)) hW.2.1
    exact_mod_cast (show i₀ ≤ g.K by omega)
  have h_le_hyp_7698 : g.β * sc.T ≤ sc.G := by
    have := pow_le_pow_right₀ hB1 (show 1 ≤ c by omega)
    rw [pow_one] at this
    linarith
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ 2 / 5 * sc.G := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 h_ne_zero_hyp_1696.le
    linarith
  have val_fld_4718 : 2 ≤ sc.G := by
    have h_step_hyp_48100 : (10 : ℝ) ^ 1 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at h_step_hyp_48100
    have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans h_step_hyp_48100 h_step_hyp_56632.1
    have := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
    linarith
  have val_fld_4290 : sc.G ≤ sc.G ^ 3 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have h_le_hyp_1972 : (ϖ : ℝ) * sc.G ^ 2 ≤ 2 / 5 * sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_7598 (sq_nonneg sc.G)
    linarith
  have hR := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * sc.G ^ 2 by positivity)
  refine ⟨q, q', N₁, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, ⟨polynomial_rings_eq_lem_1442⟩, ⟨h_ne_zero_hyp_1986⟩, ⟨val_fld_4070⟩, J₁, fun α => (h_le_hyp_5118 α).some,
    by linarith [le_trans (le_max_left _ _) (le_max_left (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))], h_le_hyp_6428, h_step_hyp_25678, h_log_le_hyp_954, ?_, ?_, Nat.le_ceil _, by linarith⟩
  · have h_step_hyp_58618 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ q' := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ h_le_hyp_8702] at h_step_hyp_58618
    linarith
  · have h_step_hyp_50910 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ N₁ := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ h_le_hyp_8702] at h_step_hyp_50910
    linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
