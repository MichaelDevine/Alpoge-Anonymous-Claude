module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralLePred6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace Chain2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem MatrixLinearNs92.mono {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S l : ℝ} {e : ℝ → ℝ≥0} {q : ℕ} [NeZero q] {X X' E E' : ℝ}
    (h : MatrixLinearNs92 w ω S l e q X E) (hX : X ≤ X') (hE : E ≤ E') : MatrixLinearNs92 w ω S l e q X' E' := by
  obtain ⟨B, err, hH, hB, h_sum_hyp_8⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

theorem convex_measure_eq_lem_4316 (b : ℕ) : Nat.sqrt (b ^ 6) * b = b ^ 4 := by
  have : b ^ 6 = b ^ 3 * b ^ 3 := by ring
  rw [this, Nat.sqrt_eq]; ring

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem log_le_lem_1000 : 0 ≤ Real.log b := le_trans zero_le_one hs.log_le_lem_1448

theorem convex_measure_le_lem_4112 : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.artin_galois_le_lem_2378
  have h1 := hs.artin_galois_le_lem_2186
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have h_step_hyp_38566 : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) h_step_hyp_38566

theorem core_arithmetic_eq_lem_36 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : ConvexMeasureNs1166 l e₀) {X₀ E₀ h_step_hyp_14878 h_step_hyp_49568 : ℝ} {R : ℕ}
    (h_eq_hyp_1320 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (val_fld_1558 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_le_hyp_11880 : 2 * l * S ^ (1 / 4 : ℝ) + h_step_hyp_14878 ≤ l * S) (h_mem_hyp_680 : h_step_hyp_49568 ≤ S ^ (-(1 / 2) : ℝ))
    (val_fld_2826 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ h_step_hyp_14878) (hE : E₀ + R * (12 / S) ≤ h_step_hyp_49568)
    (h0 : MatrixLinearNs92 w ω S l e₀ (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, MatrixLinearNs92 w ω S l ((convex_measure_eq_lem_5644 K)^[r] e₀) (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have h_le_hyp_6554 : 0 ≤ hs.U := by
    unfold U; have := hs.log_le_lem_440; have := hs.prop_fld_954; positivity
  have hb1 := hs.artin_galois_le_lem_2964
  have h_log_hyp_476 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_log_le_hyp_158 : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.log_le_lem_1000
  have h_step_hyp_5678 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.artin_galois_eq_of_log_card_lem_2 (Nat.le_self_pow (by norm_num) b) (by rw [h_log_hyp_476]; linarith)
  have h_step_hyp_4162 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.artin_galois_eq_of_log_card_lem_2 (Nat.le_self_pow (by norm_num) b) (by rw [h_log_le_hyp_158]; linarith)
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have h_mem_hyp_962 := ih (by omega)
    have h_coeff_eq_hyp_48 := he₀.iterate K r
    have hm := convex_measure_le_lem_990 hs.log_le_lem_440 h_coeff_eq_hyp_48
    have hm0 := convex_measure_le_lem_2394 hs.log_le_lem_440.le ((convex_measure_eq_lem_5644 K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have h_step_hyp_62182 : X₀ + 2 * r * hs.U + 2 * hs.U ≤ h_step_hyp_14878 := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.artin_galois_le_lem_2186; positivity
    have h_step_hyp_59776 : E₀ + r * (12 / S) + 12 / S ≤ h_step_hyp_49568 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.artin_galois_le_lem_2186; positivity
    have h_step_hyp_50038 : 2 / S + 10 / S = 12 / S := by ring
    have h_step_hyp_48100 : (0 : ℝ) ≤ 10 / S := by have := hs.artin_galois_le_lem_2186; positivity
    have h_log_hyp_228 : IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_eq_hyp_1320 (by positivity) (by linarith [hs.log_le_lem_440])]
    have h1 := hs.log_prop_lem_10 h_coeff_eq_hyp_48 h_step_hyp_5678 h_step_hyp_4162 hs.convex_measure_le_lem_4112
      (by rw [h_log_hyp_476]; nlinarith [hs.artin_galois_le_lem_1152]) (by linarith) h_mem_hyp_962
    have val_fld_2436 : IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.artin_galois_le_of_log_lem_6 h_coeff_eq_hyp_48 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.log_prop_lem_24 (q := b ^ 6) (q₀ := b ^ 4) h_coeff_eq_hyp_48 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [h_log_hyp_476]; exact h_eq_hyp_1320)
      (by rw [h_log_hyp_476, h_log_le_hyp_158]; exact val_fld_2436)
      (by linarith) (convex_measure_eq_lem_4316 b).symm h1
    rw [← Function.iterate_succ_apply' (convex_measure_eq_lem_5644 K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [h_log_hyp_476, h_log_le_hyp_158]
      have c1 := hs.artin_galois_le_of_log_lem_6 h_coeff_eq_hyp_48 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.log_le_lem_1082 h_coeff_eq_hyp_48
      push_cast
      linarith
    · push_cast; nlinarith

end MatrixLinearNs708

instance h_step_hyp_62538 {b q : ℕ} [NeZero b] [NeZero q] (j : ℕ) : NeZero (coreArithmeticDef_1048 b q j) :=
  ⟨(Nat.one_le_iff_ne_zero.mp (abs_le_lem_360 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) j))⟩

theorem convex_measure_le_lem_2550 {b q i : ℕ} (hb : 1 ≤ b) (h_step_hyp_47216 : ∀ j < i, b ^ 4 ≤ coreArithmeticDef_1048 b q j) :
    ∀ j ≤ i, coreArithmeticDef_1048 b q j ≤ q := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hj' := h_step_hyp_47216 j (by omega)
    have h_le_hyp_6356 := ih (by omega)
    rw [core_arithmetic_le_lem_4304]
    have h_ne_zero_hyp_1932 : b * b ≤ coreArithmeticDef_1048 b q j := le_trans (by nlinarith [Nat.one_le_pow 2 b hb]) hj'
    have h1 : b ≤ Nat.sqrt (coreArithmeticDef_1048 b q j) := Nat.le_sqrt.mpr h_ne_zero_hyp_1932
    calc Nat.sqrt (coreArithmeticDef_1048 b q j) * b ≤ Nat.sqrt (coreArithmeticDef_1048 b q j) * Nat.sqrt (coreArithmeticDef_1048 b q j) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ coreArithmeticDef_1048 b q j := Nat.sqrt_le _
      _ ≤ q := h_le_hyp_6356

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem tac_step_30 [NeZero b] {q : ℕ} [NeZero q] {i : ℕ} (h_step_hyp_47216 : ∀ j < i, b ^ 4 ≤ coreArithmeticDef_1048 b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (matrix_linear_eq_zero_lem_1192 : ConvexMeasureNs1166 l e') {X₁ E₁ h_step_hyp_14878 h_step_hyp_49568 : ℝ}
    (h_le_hyp_11880 : 2 * l * S ^ (1 / 4 : ℝ) + h_step_hyp_14878 ≤ l * S) (h_mem_hyp_680 : h_step_hyp_49568 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ h_step_hyp_14878) (hE : E₁ + i * (10 / S) ≤ h_step_hyp_49568)
    (h0 : MatrixLinearNs92 w ω S l e' (coreArithmeticDef_1048 b q i) X₁ E₁) :
    ∀ t ≤ i, MatrixLinearNs92 w ω S l ((convex_measure_eq_lem_5644 K)^[t] e') (coreArithmeticDef_1048 b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have h_le_hyp_6554 : 0 ≤ hs.U := by
    unfold U; have := hs.log_le_lem_440; have := hs.prop_fld_954; positivity
  have h_step_hyp_48100 : (0 : ℝ) ≤ 10 / S := by have := hs.artin_galois_le_lem_2186; positivity
  have hb1 := hs.artin_galois_le_lem_2964
  have polynomial_rings_eq_lem_774 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := convex_measure_le_lem_2550 hb1 h_step_hyp_47216
  have h_log_hyp_370 : ∀ j ≤ i, Real.log (coreArithmeticDef_1048 b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ coreArithmeticDef_1048 b q j := by exact_mod_cast abs_le_lem_360 hb1 polynomial_rings_eq_lem_774 j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have h_mem_hyp_962 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at h_mem_hyp_962
    rw [hji]
    have h_coeff_eq_hyp_48 := matrix_linear_eq_zero_lem_1192.iterate K t
    have hm := convex_measure_le_lem_990 hs.log_le_lem_440 h_coeff_eq_hyp_48
    have hm0 := convex_measure_le_lem_2394 hs.log_le_lem_440.le ((convex_measure_eq_lem_5644 K)^[t] e')
    have h_norm_le_hyp_128 : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have h_step_hyp_11428 : X₁ + t * hs.U + hs.U ≤ h_step_hyp_14878 := by nlinarith
    have h_step_hyp_35400 : E₁ + t * (10 / S) + 10 / S ≤ h_step_hyp_49568 := by nlinarith
    have h_eq_hyp_8558 := h_log_hyp_370 (j + 1) (by omega)
    have h_log_le_hyp_1180 : 0 ≤ Real.log (coreArithmeticDef_1048 b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast abs_le_lem_360 hb1 polynomial_rings_eq_lem_774 (j + 1))
    have h_log_hyp_228 : IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[t] e') * Real.log (coreArithmeticDef_1048 b q (j + 1)) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm h_eq_hyp_8558 h_log_le_hyp_1180 (by linarith [hs.log_le_lem_440])]
    have h2 := hs.log_prop_lem_24 (q := coreArithmeticDef_1048 b q j) (q₀ := coreArithmeticDef_1048 b q (j + 1)) h_coeff_eq_hyp_48 (h_step_hyp_47216 j (by omega))
      (h_log_hyp_370 j (by omega)) (by linarith) (by linarith) (core_arithmetic_le_lem_4304 b q j) h_mem_hyp_962
    rw [← Function.iterate_succ_apply' (convex_measure_eq_lem_5644 K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.log_le_lem_1082 h_coeff_eq_hyp_48
      push_cast
      linarith
    · push_cast; linarith

end MatrixLinearNs708

namespace MatrixLinearNs708
variable {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S G L l : ℝ} {b cont_deriv_norm_eq_lem_4 K : ℕ} (hs : MatrixLinearNs708 w ω S G L l b cont_deriv_norm_eq_lem_4 K)
include hs

theorem card_exists_lem_2 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : ConvexMeasureNs1166 l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : MatrixLinearNs92 w ω S l e₀ (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (h_eq_hyp_1320 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (val_fld_1558 : S ^ (1 / 4 : ℝ) ≤ S)
    (h_le_hyp_11880 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (h_mem_hyp_680 : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (val_fld_2826 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    MatrixLinearNs92 w ω S l ((convex_measure_eq_lem_5644 K)^[N] e₀) q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have h_le_hyp_6554 : 0 ≤ hs.U := by
    unfold U; have := hs.log_le_lem_440; have := hs.prop_fld_954; positivity
  have hS1 := hs.artin_galois_le_lem_2186
  have hS0 : 0 < S := by linarith
  have hb1 := hs.artin_galois_le_lem_2964
  have polynomial_rings_eq_lem_774 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.log_le_lem_1000
  obtain ⟨i, convexMeasureDef_912, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_eq_hyp_6070⟩ := core_arithmetic_exists_of_log_lem_2 hb1 polynomial_rings_eq_lem_774 hN
  set R := N - i with hR
  have h_mem_hyp_1210 : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := by positivity
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := by positivity
  have h_step_hyp_54020 := hs.core_arithmetic_eq_lem_36 he₀ (R := R) h_eq_hyp_1320 val_fld_1558 h_le_hyp_11880 h_mem_hyp_680 val_fld_2826 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := convex_measure_le_lem_2550 hb1 h_eq_hyp_6070
  have h_le_hyp_12382 : (1 : ℝ) ≤ coreArithmeticDef_1048 b q i := by exact_mod_cast abs_le_lem_360 hb1 polynomial_rings_eq_lem_774 i
  have h_log_hyp_148 : Real.log (coreArithmeticDef_1048 b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have h_le_hyp_1702 : b ≤ coreArithmeticDef_1048 b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [core_arithmetic_eq_lem_18846] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := core_arithmetic_le_lem_1656 (h_eq_hyp_6070 j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have h_log_hyp_476 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have h_step_hyp_5678 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.artin_galois_eq_of_log_card_lem_2 (Nat.le_self_pow (by norm_num) b) (by rw [h_log_hyp_476]; linarith)
  have h_step_hyp_46652 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => coreArithmeticDef_1048 b q i) := hs.artin_galois_eq_of_log_card_lem_2 h_le_hyp_1702 (by linarith)
  have h_step_hyp_62604 : (coreArithmeticDef_1048 b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (coreArithmeticDef_1048 b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast polynomial_rings_eq_of_mvpoly_poly_lem_560.le
    have := hs.convex_measure_le_lem_4112
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have h_eq_hyp_8944 := he₀.iterate K R
  have hm := convex_measure_le_lem_990 hs.log_le_lem_440 h_eq_hyp_8944
  have hm0 := convex_measure_le_lem_2394 hs.log_le_lem_440.le ((convex_measure_eq_lem_5644 K)^[R] e₀)
  have h_log_hyp_228 : IsIntegralLePred6 l ((convex_measure_eq_lem_5644 K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm h_eq_hyp_1320 (by positivity) (by linarith [hs.log_le_lem_440])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have h_le_hyp_15410 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have h_le_hyp_15434 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have h_lt_hyp_114 : (0 : ℝ) ≤ 2 / S := by positivity
  have h_coeff_eq_hyp_48 := hs.log_prop_lem_10 h_eq_hyp_8944 h_step_hyp_5678 h_step_hyp_46652 h_step_hyp_62604 (by rw [h_log_hyp_476]; nlinarith [hs.artin_galois_le_lem_1152])
    (by linarith) h_step_hyp_54020
  have h_log_le_hyp_932 : 0 ≤ Real.log (coreArithmeticDef_1048 b q i) := Real.log_nonneg h_le_hyp_12382
  have h_log_hyp_358 : Real.log (coreArithmeticDef_1048 b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have prop_fld_20 : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast polynomial_rings_eq_of_mvpoly_poly_lem_560.le) prop_fld_20)
  have h_tendsto_hyp_12 := hs.artin_galois_le_of_log_lem_6 h_eq_hyp_8944 (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (coreArithmeticDef_1048 b q i))
    (by linarith) (by rw [h_log_hyp_476] at h_log_hyp_358 ⊢; linarith)
  have h_eq_hyp_8180 := h_coeff_eq_hyp_48.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have polynomial_rings_eq_lem_148 := hs.tac_step_30 h_eq_hyp_6070 hq h_eq_hyp_8944 (h_step_hyp_14878 := X₀ + (2 * N + 1) * hs.U) (h_step_hyp_49568 := E₀ + (12 * N + 2) / S) h_le_hyp_11880 h_mem_hyp_680
    (by linarith) (by linarith) h_eq_hyp_8180 i le_rfl
  rw [Nat.sub_self] at polynomial_rings_eq_lem_148
  have h_closed_hyp_28 : MatrixLinearNs92 w ω S l ((convex_measure_eq_lem_5644 K)^[i] ((convex_measure_eq_lem_5644 K)^[R] e₀)) q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := polynomial_rings_eq_lem_148
  rw [← Function.iterate_add_apply] at h_closed_hyp_28
  have h_le_hyp_14212 : i + R = N := by omega
  rw [h_le_hyp_14212] at h_closed_hyp_28
  exact h_closed_hyp_28.mono (by linarith) (by linarith)

end MatrixLinearNs708

end Chain2
end AnalyticZeroFree
