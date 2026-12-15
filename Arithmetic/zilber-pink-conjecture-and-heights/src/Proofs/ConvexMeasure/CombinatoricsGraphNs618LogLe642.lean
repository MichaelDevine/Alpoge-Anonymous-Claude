module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasure900
public import Proofs.CoreArithmetic.WittSubspaceNs8CoreArithmetic2860
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart31
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs346
open AnalyticZeroFree.WittSubspaceNs8

theorem log_le_lem_642 {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have val_fld_1682 : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold convexMeasureDef_282 convexMeasureDef_444
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem convex_measure_le_of_log_lem_12 {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (diff_on_diff_exists_lem_8 : Real.log B ≤ ℓ) :
    (combinatorics_graph_le_lem_1572 B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have h_step_hyp_24144 : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg h_step_hyp_24144
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (combinatorics_graph_le_lem_1572 B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold combinatorics_graph_le_lem_1572; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have val_fld_2436 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem convex_measure_le_lem_3954 {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (val_fld_3706 : B ≤ convexMeasureDef_534 m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_deriv_hyp_20 : 0 < wd) :
    wd ≤ convexMeasureDef_580 m wd r B ∧ convexMeasureDef_580 m wd r B ≤ 3 * m * wd / B := by
  have h_le_hyp_3382 : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h_step_hyp_7346 : 4 * (B + 1) ≤ convexMeasureDef_900 (convexMeasureDef_534 m) := by
    unfold convexMeasureDef_900; unfold convexMeasureDef_534 at val_fld_3706 ⊢; omega
  have h_step_hyp_33158 : convexMeasureDef_900 (convexMeasureDef_534 m) ≤ m := by
    unfold convexMeasureDef_900 convexMeasureDef_534; omega
  have h_step_hyp_58026 : 4 * ((B : ℝ) + 1) ≤ (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) := by exact_mod_cast h_step_hyp_7346
  have h_le_hyp_1332 : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by exact_mod_cast h_step_hyp_33158
  have hg1 : 1 ≤ convexMeasureDef_444 B := by
    unfold convexMeasureDef_444; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : convexMeasureDef_444 B ≤ 7 / 3 := by
    unfold convexMeasureDef_444; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, norm_le_lem_480⟩ := hr
  have prop_fld_1538 : (0 : ℝ) ≤ (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) := by positivity
  unfold convexMeasureDef_580
  constructor
  · have h_step_hyp_9732 : 2 * (B : ℝ) ≤ convexMeasureDef_444 B * (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ convexMeasureDef_444 B * (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_9732 h_deriv_hyp_20.le]
  · have h_step_hyp_9732 : convexMeasureDef_444 B * (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) * r ≤ 6 * m := by
      calc convexMeasureDef_444 B * (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_9732 hwB]

theorem log_sum_le_lem_116 (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem log_sum_le_lem_22 {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (h_deriv_hyp_20 : 0 < wd)
    (hℓ : 200 ≤ ℓ) (diff_on_diff_exists_lem_8 : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
        (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
        (combinatorics_graph_le_lem_1572 B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : convexMeasureDef_534 m ≤ m := by unfold convexMeasureDef_534; omega
  have h_log_le_hyp_1030 : ∀ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log B ≤ ℓ := by
    intro B hB
    have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have val_fld_3706 : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this val_fld_3706).trans diff_on_diff_exists_lem_8
  have hwn : ∀ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
      (combinatorics_graph_le_lem_1572 B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast val_fld_2436
    obtain ⟨h0, h1⟩ := log_le_lem_642 val_fld_2436
    have hN := convex_measure_le_of_log_lem_12 val_fld_2436 hℓ (h_log_le_hyp_1030 B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have h_abs_hyp_36 : ∀ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B *
        (combinatorics_graph_le_lem_1572 B : ℝ) * convexMeasureDef_580 m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := convex_measure_le_lem_3954 hm val_fld_2436 (Finset.mem_Icc.mp hB).2 hr h_deriv_hyp_20
      have h0 := (log_le_lem_642 val_fld_2436).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans h_deriv_hyp_20.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum h_abs_hyp_36
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (log_sum_le_lem_116 _).trans ?_
          have hc : Real.log (convexMeasureDef_534 m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (convexMeasureDef_534 m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (convexMeasureDef_534 m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show convexMeasureDef_534 m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem convex_measure_le_lem_2014 {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ convexMeasureDef_534 m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold convexMeasureDef_534
  omega

theorem convex_measure_le_lem_4160 (B₁ : ℕ) : 0 ≤ logDef_4 B₁ := by
  unfold logDef_4 convexMeasureDef_900
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem convex_measure_le_lem_2060 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : logSumDef_16 m k wd r μ i ≤ logDef_4 (convexMeasureDef_534 m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [convex_measure_eq_zero_lem_114 h_deriv_hyp_20 hr hk hμ i]
    exact convex_measure_le_lem_4160 _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (convex_measure_le_lem_398 m k h_deriv_hyp_20 hr μ i).trans (convex_measure_le_lem_3410 (convex_measure_le_lem_2014 hm) h0 i)

theorem abs_le_lem_778 {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : convexMeasureDef_92 k lam μ ≤ 1 := by
  unfold convexMeasureDef_92
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem convex_measure_lt_lem_214 {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) : 0 < convexMeasureDef_580 m wd r B := by
  unfold convexMeasureDef_580 convexMeasureDef_444 convexMeasureDef_900
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem convex_measure_eq_lem_3890 {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (h_deriv_hyp_20 : 0 < wd) (hr : 0 < r) :
    ConvexMeasureNs1910 (2 * m) (fun i μ => (logSumDef_16 m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (cont_eq_of_measurable_lem m k wd r i).real_toNNReal,
    ⟨(logDef_4 (convexMeasureDef_534 m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (convex_measure_le_lem_2060 hm hk h_deriv_hyp_20 hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (measurable_eq_lem_80 m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (logSumDef_16 m k wd r μ i).toNNReal = 0
  suffices h : logSumDef_16 m k wd r μ i = 0 by rw [h]; simp
  unfold logSumDef_16
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := CoreArithmeticNs3406.core_arithmetic_eq_zero_lem_116 (abs_le_lem_778 hk (convex_measure_lt_lem_214 (m := m) (B := B) (by omega) h_deriv_hyp_20 hr) μ)
    (B := B + 5) (by omega) (combinatorics_graph_le_lem_1572 B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem log_le_lem_570 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold convexMeasureDef_282 convexMeasureDef_444
  positivity

theorem log_sum_mem_lem_28 {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (convexMeasureDef_534 m), (Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) * convexMeasureDef_444 B).toNNReal •
      card_exists_lem_2 (convexMeasureDef_92 k (convexMeasureDef_580 m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (combinatorics_graph_le_lem_1572 B)) i μ : ℝ) =
      logSumDef_16 m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, convex_measure_eq_lem_4648]
  unfold logSumDef_16
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (log_le_lem_570 B)]
  push_cast
  ring


theorem convex_measure_prop_of_prime_lem_56 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.ConvexMeasureNs74 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.ConvexMeasureNs74 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem convex_measure_eq_lem_7536 (A α : ℕ) (x : ℝ) :
    (absDef_2 A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [absDef_2, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem convex_measure_le_lem_826 {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem convex_measure_le_of_log_lem_20 {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (diff_on_diff_exists_lem_8 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end ConvexMeasureNs346
end AnalyticZeroFree
