module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMovePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs118

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (ν : A.ConvexMeasureNs) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end ConvexMeasureNs118

namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

section Helpers
variable (ν : A.ConvexMeasureNs) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem convex_measure_le_lem_3554 {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_lt_hyp_82 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_ne_zero_hyp_1158 : 0 < β := by linarith
  have h_eq_hyp_4494 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have coreArithmeticDef_2398 : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have matrix_linear_eq_lem_9940 : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left coreArithmeticDef_2398 ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem convex_measure_lt_lem_196 {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : ConvexMeasureNs1194 y 1 R) : ConvexMeasureNs1194 y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have MatrixLinearNs996 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ MatrixLinearNs996]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ MatrixLinearNs996]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) MatrixLinearNs996.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem log_le_of_disjoint_lem [NeZero B] {I : Fin B →
    Finset CombinatoricsGraphNs16} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        ConvexMeasureNs118.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.IsLogLePred24 C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (h_le_hyp_7382 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs1194 y 1 R) :
    -d.logSumDef_14 ν y ≤ 3 * β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have WittSubspaceNs1172 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254
  have n0 : 0 ≤ n := convex_measure_eq_zero_lem_728 _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR WittSubspaceNs1172]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have MatrixLinearNs1366 : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have MatrixLinearNs996 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 MatrixLinearNs996
  have diff_on_diff_exists_lem_8 : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR WittSubspaceNs1172]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with h_lt_hyp_82
  have h_step_hyp_53894 : a * ϱ = a * n + 1 := by
    rw [h_lt_hyp_82]
    field_simp
  have h_lt_hyp_412 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_eq_hyp_4494 : 0 < Λ := by positivity
  have h_step_hyp_8422 : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [h_step_hyp_53894]
        nlinarith
      rw [hΛ, div_le_iff₀ h_lt_hyp_412]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_7382 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have h_eq_hyp_7516 : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := ConvexMeasureNs118.witt_subspace_exists_lem_6 (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    h_eq_hyp_4494 ε0 (by rw [e, div_le_iff₀ MatrixLinearNs996]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one MatrixLinearNs996]
        exact h_step_hyp_8422
      nlinarith)
    (by rw [e]; exact ⟨polynomial_rings_eq_lem_7266, convex_measure_lt_lem_196 hN hy⟩)
  have hc := convex_measure_le_lem_3554 hβ hB (by linarith) h_lt_hyp_412 ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [h_step_hyp_53894]
    ring
  have h_le_hyp_4944 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) h_le_hyp_4944)
  linarith

private theorem bound {I : Fin B → Finset CombinatoricsGraphNs16} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        ConvexMeasureNs118.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.IsLogLePred24 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (hy : ConvexMeasureNs1194 y 1 R) : -d.logSumDef_14 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have constantZero : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨constantZero.ne'⟩
  have WittSubspaceNs1172 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero
  have a0 : 0 ≤ a := (ConvexMeasureNs118.convex_measure_le_lem_356 ν c ⟨0, constantZero⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have matrix_linear_eq_lem_662 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_le_hyp_11092 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow WittSubspaceNs1172 (by norm_num)
  have h_le_hyp_7382 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le WittSubspaceNs1172 (by norm_num)
  have h_le_hyp_7594 : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le WittSubspaceNs1172 (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at matrix_linear_eq_lem_662 h_le_hyp_11092 h_le_hyp_7382 h_le_hyp_7594 ⊢
  have n0 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := convex_measure_eq_zero_lem_728 _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have MatrixLinearNs1918 : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := ConvexMeasureNs118.convex_measure_le_lem_2126 d ν c hs .univ polynomial_rings_eq_lem_7266
    rw [ConvexMeasureNs118.matrix_lt_lem_66] at hp
    have nR : norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R := ConvexMeasureNs118.convex_measure_le_lem_1234 (ConvexMeasureNs118.convex_measure_eq_lem_1214 A) R.cast_nonneg hy
    have matrix_linear_eq_lem_6810 : a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul h_le_hyp_7594 matrix_linear_eq_lem_6810 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by positivity
    nlinarith
  · push Not at small
    have := log_le_of_disjoint_lem d ν c hI fixed hs hC₀ C0 h_le_hyp_11092 matrix_linear_eq_lem_662 h_le_hyp_7382 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) polynomial_rings_eq_lem_7266 hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by positivity
    nlinarith

end Helpers

theorem convex_measure_eventually_lem_82 : ∀ᶠ C in atTop, d.IsLogPrimeDisjointLePred C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.expDef_50.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R polynomial_rings_eq_lem_7266 hy
  rw [← ConvexMeasureNs118.convex_measure_mem_lem_360 d ν g⁻¹ polynomial_rings_eq_lem_7266, ← ConvexMeasureNs118.combinatorics_graph_eq_lem_1390 g⁻¹ y]
  refine bound d (ConvexMeasureNs118.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (ConvexMeasureNs118.convex_measure_eq_lem_2826 ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g⁻¹)
    (ConvexMeasureNs118.convex_measure_eq_lem_1128 g⁻¹ (convex_measure_iff_lem_166.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end ConvexMeasureNs62
end PlacedTensorLiouville
