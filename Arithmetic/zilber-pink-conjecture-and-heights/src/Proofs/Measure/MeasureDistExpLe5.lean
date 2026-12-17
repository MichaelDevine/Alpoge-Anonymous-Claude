module
public import Proofs.Measure.MeasureZmodDist67
public import Mathlib.Analysis.Complex.ExponentialBounds

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem log_sqrt_le_lem_75 {S : ℝ} (hS : 100 ≤ S) : Real.log S ≤ 3 / 4 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS0.le
  have hx : 0 ≤ 3 / 4 * Real.sqrt S := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx 4
  rw [Real.log_le_iff_le_exp hS0]
  refine le_trans ?_ h1
  have h4 : (3 / 4 * Real.sqrt S) ^ 4 = 81 / 256 * S ^ 2 := by
    rw [mul_pow, show Real.sqrt S ^ 4 = (Real.sqrt S ^ 2) ^ 2 by ring, hsq]; norm_num
  have h_step_43846 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4, h_step_43846, le_div_iff₀ (by norm_num)]
  nlinarith

theorem sqrt_le_lem_71 {S : ℝ} (hS : 100 ≤ S) : 10 ≤ Real.sqrt S := by
  rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hS

theorem log_sqrt_le_lem_57 {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (h_step_27843 : ν ≤ S ^ 2) :
    1 ≤ 1 + Real.log (ν * S) ∧ 1 + Real.log (ν * S) ≤ 47 / 20 * Real.sqrt S := by
  have hS0 : 0 < S := by linarith
  have h_step_52294 : 0 < ν * S := by positivity
  have h1 : 1 ≤ ν * S := by nlinarith
  refine ⟨by linarith [Real.log_nonneg h1], ?_⟩
  have h3 : Real.log (ν * S) ≤ Real.log (S ^ 3) :=
    Real.log_le_log h_step_52294 (by nlinarith)
  rw [Real.log_pow] at h3
  have := log_sqrt_le_lem_75 hS
  have := sqrt_le_lem_71 hS
  push_cast at h3
  nlinarith

theorem log_sqrt_le_lem_72 {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν) (h_step_27843 : ν ≤ S ^ 2) :
    20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := by
  obtain ⟨aux_sym_9303, hL⟩ := log_sqrt_le_lem_57 hS hν h_step_27843
  have hs := sqrt_le_lem_71 hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hu : 0 ≤ Real.sqrt S - 10 := by linarith
  have hc0 : 0 ≤ Real.sqrt S ^ 2 / 20 - 1 / 10 := by nlinarith
  have hLc : 1 + Real.log (ν * S) ≤ (Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2 := by
    nlinarith [mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu,
      mul_nonneg (mul_nonneg hu hu) (mul_nonneg hu hu)]
  have ht : Real.sqrt (1 + Real.log (ν * S)) ≤ S / 20 - 1 / 10 := by
    calc Real.sqrt (1 + Real.log (ν * S)) ≤ Real.sqrt ((Real.sqrt S ^ 2 / 20 - 1 / 10) ^ 2) :=
          Real.sqrt_le_sqrt hLc
      _ = Real.sqrt S ^ 2 / 20 - 1 / 10 := Real.sqrt_sq hc0
      _ = S / 20 - 1 / 10 := by rw [hsq]
  have aux_sym_9449 : 0 ≤ Real.sqrt (1 + Real.log (ν * S)) := Real.sqrt_nonneg _
  have h1 : ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) :=
    mul_le_mul_of_nonneg_right h_step_27843 aux_sym_9449
  have h2 : S ^ 2 * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 2 * (S / 20 - 1 / 10) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  nlinarith

theorem le_of_log_lem_64 {y : ℝ} (hy : 1 ≤ y) {k : ℕ} (hk : 1 + Real.log y ≤ k) : 100 * y ^ 4 ≤ (100 : ℝ) ^ k := by
  have hy0 : 0 < y := by linarith
  have aux_sym_4384 : Real.exp 4 ≤ 100 := by
    have h := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have aux_sym_6640 : 1 ≤ k := by
    have := Real.log_nonneg hy
    exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : Real.log y ≤ m := by push_cast at hk; linarith
  have h_step_8918 : y ^ 4 = Real.exp (4 * Real.log y) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hy0]
  have h1 : Real.exp (4 * Real.log y) ≤ Real.exp (4 * m) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (4 * m) = Real.exp 4 ^ m := by rw [mul_comm, Real.exp_nat_mul]
  have h3 : Real.exp 4 ^ m ≤ (100 : ℝ) ^ m := by gcongr
  rw [pow_succ (100 : ℝ) m, h_step_8918]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 100 by norm_num) m]

theorem dist_log_le_lem {L : Type} [aux_sym_7861 L] {x : aux_sym_6440 L} (hx : AuxNs3858 x) {ν S : ℝ} (hS : 100 ≤ S) (hν : 1 ≤ ν)
    (h_step_27843 : ν ≤ S ^ 2) (hn : aux_sym_2804 x ≤ ν) :
    dist x (x.aux_decl_133 (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤ 1 / (3 * S) := by
  obtain ⟨aux_sym_9303, hL⟩ := log_sqrt_le_lem_57 hS hν h_step_27843
  have hs := sqrt_le_lem_71 hS
  have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := by linarith
  have hy1 : 1 ≤ ν * S := by nlinarith
  obtain ⟨k, aux_sym_6640, h_step_22207, h_step_10396⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 + Real.log (ν * S) ≤ k ∧ (k : ℝ) ≤ 1 + Real.log (ν * S) + 1 :=
    ⟨⌈1 + Real.log (ν * S)⌉₊, Nat.one_le_iff_ne_zero.2 (by intro h; rw [Nat.ceil_eq_zero] at h; linarith),
      Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩
  have hyk := le_of_log_lem_64 hy1 h_step_22207
  generalize h_step_47527 : 1 + Real.log (ν * S) = Λ at aux_sym_9303 hL h_step_22207 h_step_10396 ⊢
  have h_step_41177 : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt (by linarith)
  have h_step_14728 : 1 ≤ Real.sqrt Λ := by have := Real.sqrt_le_sqrt aux_sym_9303; rwa [Real.sqrt_one] at this
  have ha0 : 0 < 20 * ν * Real.sqrt Λ := by positivity
  have aux_sym_2090 : (20 * ν * Real.sqrt Λ) ^ 2 = 400 * ν ^ 2 * Λ := by rw [mul_pow, mul_pow, h_step_41177]; ring
  generalize ha : 20 * ν * Real.sqrt Λ = a at ha0 aux_sym_2090 ⊢
  have aux_sym_9233 : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal _ ha0.le
  have h_step_39571 : 0 < a.toNNReal := Real.toNNReal_pos.2 ha0
  have h := hx.dist_of_nnreal_lem_2 hn h_step_39571 aux_sym_6640
  rw [aux_sym_9233] at h
  have hq : 2 * k * ν ^ 2 / a ^ 2 ≤ 1 / 100 := by
    rw [aux_sym_2090, div_le_iff₀ (by positivity)]; nlinarith
  have aux_sym_2439 : 0 ≤ 2 * k * ν ^ 2 / a ^ 2 := by positivity
  have hr : a ^ 2 * (2 * k * ν ^ 2 / a ^ 2) ^ k ≤ a ^ 2 * (1 / 100) ^ k := by gcongr
  have hrk : (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hr0 : 0 ≤ (1 / 100 : ℝ) ^ k := by positivity
  have e1 : (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ 1 := by
    calc (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) ≤ (1 / 100 : ℝ) ^ k * (100 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hyk hr0
      _ = 1 := hrk
  have e2 : 36 * Λ ≤ ν ^ 2 * S ^ 2 := by
    have h_step_48463 : 36 * Λ ≤ 85 * Real.sqrt S := by linarith
    have h_step_49251 : 85 * Real.sqrt S ≤ S ^ 2 := by nlinarith
    have h_step_38248 : 1 ≤ ν ^ 2 := by nlinarith
    have : S ^ 2 ≤ ν ^ 2 * S ^ 2 := le_mul_of_one_le_left (by positivity) h_step_38248
    linarith
  have h_step_2030 : a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) ≤ 1 := by
    rw [aux_sym_2090]
    calc 400 * ν ^ 2 * Λ * (1 / 100 : ℝ) ^ k * (9 * S ^ 2)
        = (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (36 * Λ) := by ring
      _ ≤ (100 * (1 / 100 : ℝ) ^ k * ν ^ 2 * S ^ 2) * (ν ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (1 / 100 : ℝ) ^ k * (100 * (ν * S) ^ 4) := by ring
      _ ≤ 1 := e1
  have aux_sym_8433 : dist x (x.aux_decl_133 a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ 1 := by
    have h_step_256 : (0 : ℝ) ≤ 9 * S ^ 2 := by positivity
    calc dist x (x.aux_decl_133 a.toNNReal) ^ 2 * (9 * S ^ 2) ≤ a ^ 2 * (1 / 100) ^ k * (9 * S ^ 2) :=
          mul_le_mul_of_nonneg_right (h.trans hr) h_step_256
      _ ≤ 1 := h_step_2030
  have hfin : dist x (x.aux_decl_133 a.toNNReal) ^ 2 ≤ (1 / (3 * S)) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    nlinarith
  have hc : 0 ≤ 1 / (3 * S) := by positivity
  calc dist x (x.aux_decl_133 a.toNNReal) = Real.sqrt (dist x (x.aux_decl_133 a.toNNReal) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt ((1 / (3 * S)) ^ 2) := Real.sqrt_le_sqrt hfin
    _ = 1 / (3 * S) := Real.sqrt_sq hc

end aux_sym_9833
