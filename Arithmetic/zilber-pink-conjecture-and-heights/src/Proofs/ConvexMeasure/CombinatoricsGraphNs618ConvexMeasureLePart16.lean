module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExistsPred56
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure92
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticLe
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs150
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_2578 {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : coreArithmeticDef_1862 t lam μ ≤ 1 := by
  unfold coreArithmeticDef_1862 coreArithmeticDef_1354 coreArithmeticDef_1146
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem measurable_le_lem_20 (t lam : ℝ) : Measurable (coreArithmeticDef_1862 t lam) := by
  unfold coreArithmeticDef_1862 coreArithmeticDef_1354 coreArithmeticDef_1146
  fun_prop

theorem convex_measure_prop_of_measurable_lem_64 {γ : ℝ → ℝ} (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : ConvexMeasureNs1910 m (card_exists_lem_2 γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (CoreArithmeticNs3406.measurable_eq_lem_224 h_step_hyp_26646 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (CoreArithmeticNs3406.convex_measure_le_lem_1464 (by positivity) r (Nat.le_succ i))
  · funext μ
    show (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) _ r i).toNNReal = 0
    rw [CoreArithmeticNs3406.core_arithmetic_eq_zero_lem_116 (hγ μ) hB r (hm.trans hi)]
    simp

theorem convex_measure_le_lem_1836 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (card_exists_lem_2 γ e r i μ : ℝ) ≤ r / 4 := by
  show ((CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)]
  exact CoreArithmeticNs3406.convex_measure_le_lem_4164 (hγ μ) he r i

theorem convex_measure_le_lem_3252 (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (card_exists_lem_2 γ e r i μ : ℝ) ≤ card_exists_lem_2 γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e r i).toNNReal : ℝ) ≤ ((CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _), Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)]
  exact CoreArithmeticNs3406.convex_measure_le_lem_3744 he r i

theorem log_abs_le_lem_104 {t lam : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(card_exists_lem_2 (coreArithmeticDef_1862 t lam) e r i μ : ℝ) - card_exists_lem_2 (coreArithmeticDef_1862 t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (card_exists_lem_2 (coreArithmeticDef_1862 t lam) e r i x : ℝ) = CoreArithmeticNs3406.card_exists_lem_2 (coreArithmeticDef_1862 t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (CoreArithmeticNs3406.convex_measure_le_lem_2340 _ _ _ _)
  rw [hc, hc]
  have h1 := CoreArithmeticNs3406.abs_le_lem_402 (γ := coreArithmeticDef_1862 t lam μ) (γ' := coreArithmeticDef_1862 t lam μ') he r i
  have hg : ∀ x, 0 < x → coreArithmeticDef_1862 t lam x = ConvexMeasureNs1482.wittSubspaceDef_534 t lam x := by
    intro x hx
    unfold coreArithmeticDef_1862 coreArithmeticDef_1354 coreArithmeticDef_1146 ConvexMeasureNs1482.wittSubspaceDef_534
    rw [max_eq_left hx.le]
    ring
  have h2 := ConvexMeasureNs1482.log_abs_le_lem_116 ht core_arithmetic_prop_lem_1342 hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (coreArithmeticDef_1862 t lam μ) 0 - max (coreArithmeticDef_1862 t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem convex_measure_eq_lem_7284 {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    card_exists_lem_2 (convexMeasureDef_92 k lam) e N = card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (CoreArithmeticNs3406.card_exists_lem_2 (convexMeasureDef_92 k lam μ) e N i).toNNReal =
    (CoreArithmeticNs3406.card_exists_lem_2 (coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : convexMeasureDef_92 k lam μ = coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold convexMeasureDef_92 coreArithmeticDef_1862 coreArithmeticDef_1354 coreArithmeticDef_1146
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : convexMeasureDef_92 k lam μ ≤ 0 := by
      unfold convexMeasureDef_92
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have matrix_linear_eq_lem_6442 : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [matrix_linear_eq_lem_6442]
      linarith
    have h2 : coreArithmeticDef_1862 (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold coreArithmeticDef_1862 coreArithmeticDef_1354 coreArithmeticDef_1146
      rw [max_eq_right hμ.le]
      simp
    rw [CoreArithmeticNs3406.measurable_eq_zero_lem_4 h1 he, CoreArithmeticNs3406.measurable_eq_zero_lem_4 h2 he]

theorem convex_measure_eq_zero_lem_788 (γ : ℝ → ℝ) (e : ℝ) : card_exists_lem_2 γ e 0 = 0 := by
  funext i μ
  show (CoreArithmeticNs3406.card_exists_lem_2 (γ μ) e 0 i).toNNReal = 0
  simp [CoreArithmeticNs3406.card_exists_lem_2]

theorem convex_measure_eq_lem_2874 (H N' : ℕ) : Loc (coreArithmeticDef_852 H N') := by
  refine ⟨{val_iff_lem_8 H 0, val_iff_lem_8 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (val_iff_lem_8 H 0) = y (val_iff_lem_8 H 0) := hxy _ (by simp)
  have h1 : x (val_iff_lem_8 N' 1) = y (val_iff_lem_8 N' 1) := hxy _ (by simp)
  simp only [coreArithmeticDef_852, core_arithmetic_iff_lem_206, artinGaloisDef_50]
  rw [h0, h1]

theorem convex_measure_eq_lem_6296 (N' : ℕ) : Loc (coreArithmeticDef_2252 N') := by
  refine ⟨{val_iff_lem_8 N' 2, val_iff_lem_8 N' 1}, fun x y hxy => ?_⟩
  have h0 : x (val_iff_lem_8 N' 2) = y (val_iff_lem_8 N' 2) := hxy _ (by simp)
  have h1 : x (val_iff_lem_8 N' 1) = y (val_iff_lem_8 N' 1) := hxy _ (by simp)
  simp only [coreArithmeticDef_2252, core_arithmetic_iff_lem_206, artinGaloisDef_50]
  rw [h0, h1]

theorem polynomial_rings_le_lem {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (h_finrank_le_hyp_28 : Real.log S ≤ L) (h_eq_hyp_4060 : Real.log G ≤ L) (h_step_hyp_25244 : Real.log Y ≤ L) (hY : 1 ≤ Y) (matrix_linear_eq_lem_13028 : 1 ≤ z)
    (h_step_hyp_3496 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (val_fld_4140 : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have h_le_hyp_7830 : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_le_hyp_11494 : 0 < σ := by linarith
  have h_step_hyp_25610 : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have h_step_hyp_21172 : 0 < z := by linarith
  have h_step_hyp_13012 : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log h_step_hyp_21172 h_step_hyp_3496
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_log_le_hyp_740 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) h_step_hyp_25610
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) h_step_hyp_21172.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_log_le_hyp_220 : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have h_log_le_hyp_1070 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_hyp_11494.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [h_step_hyp_60346, hA]; linarith
  have val_fld_918 : A ≤ 5 * L := by rw [h_step_hyp_60346, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_lt_hyp_894 : 0 ≤ ρ := by positivity
  have h_step_hyp_33240 : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_le_hyp_11494.le
    linarith
  have h_le_hyp_1860 : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left val_fld_918 h_le_hyp_11494.le
    rw [hρ]; linarith
  have h_le_hyp_5268 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ h_lt_hyp_894 h_le_hyp_1860 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have h_val_hyp_214 : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have h_log_le_hyp_70 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have h_le_hyp_11608 : 0 ≤ lam := le_trans (by positivity) val_fld_4140
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left h_le_hyp_5268 h_le_hyp_11608
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 h_val_hyp_214 h_log_le_hyp_70 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_le_hyp_14602 : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) val_fld_4140
  have val_fld_4420 : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have h_mem_hyp_3538 : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul matrix_linear_eq_lem_13028 val_fld_4420 (by norm_num) h_step_hyp_21172.le
    linarith
  have h_dvd_hyp_98 : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_3538 h_le_hyp_11608
    linarith
  have h_step_hyp_44056 := mul_le_mul_of_nonneg_left hT val_fld_4070
  have h_le_hyp_12420 := mul_le_mul_of_nonneg_left h_le_hyp_14602 val_fld_4070
  have h_le_hyp_6158 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 val_fld_4070
  have val_fld_3972 : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have h_le_hyp_668 : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have h_le_hyp_13582 : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [h_le_hyp_668] at h_step_hyp_44056
  rw [h_le_hyp_13582] at h_le_hyp_6158
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem log_le_lem_1272 {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (h_le_hyp_15186 : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (h_step_hyp_45532 : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_le_hyp_11416 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := h_le_hyp_4048.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_le_hyp_808 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg h_le_hyp_11368
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) h_log_le_hyp_808
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end AnalyticZeroFree.ConvexMeasureNs150
