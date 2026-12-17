module
public import Proofs.Measure.MeasureIntegrableIntegralLe53
import Proofs.Measure.MeasureFilterDist34

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs549

variable {A : aux_sym_279} (d : AuxNs273 A) (ν : A.AuxNs3) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end AuxNs549

namespace AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

section Helpers
variable (ν : A.AuxNs3) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem aux_le_lem_8719 {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_step_2350 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_step_31829 : 0 < β := by linarith
  have h_step_25883 : 0 < Λ := by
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
  have aux_sym_9070 : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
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
  have aux_sym_7858 : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left aux_sym_9070 ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem aux_lem_15901 {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : AuxNs3783 y 1 R) : AuxNs3783 y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have aux_sym_3759 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ aux_sym_3759]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ aux_sym_3759]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) aux_sym_3759.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem log_le_of_finset_lem_3 [NeZero B] {I : Fin B →
    Finset aux_sym_247} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        AuxNs549.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.logDef_47 C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (h_step_26419 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (hy : AuxNs3783 y 1 R) :
    -d.aux_sym_7532 ν y ≤ 3 * β * a * aux_sym_2804 y.aux_sym_2728 + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have aux_sym_10729 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := aux_sym_2804 y.aux_sym_2728
  have n0 : 0 ≤ n := aux_sym_6881 _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR aux_sym_10729]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have aux_sym_5246 : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have aux_sym_3759 : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 aux_sym_3759
  have aux_sym_5417 : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR aux_sym_10729]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with h_step_2350
  have h_step_47705 : a * ϱ = a * n + 1 := by
    rw [h_step_2350]
    field_simp
  have h_step_10721 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_step_25883 : 0 < Λ := by positivity
  have h_step_7407 : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [h_step_47705]
        nlinarith
      rw [hΛ, div_le_iff₀ h_step_10721]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right h_step_26419 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have h_step_43083 : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := AuxNs549.aux_sym_385 (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    h_step_25883 ε0 (by rw [e, div_le_iff₀ aux_sym_3759]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left aux_sym_5417 (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one aux_sym_3759]
        exact h_step_7407
      nlinarith)
    (by rw [e]; exact ⟨aux_sym_10730, aux_lem_15901 hN hy⟩)
  have hc := aux_le_lem_8719 hβ hB (by linarith) h_step_10721 ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [h_step_47705]
    ring
  have h_step_17801 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) h_step_17801)
  linarith

private theorem bound {I : Fin B → Finset aux_sym_247} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        AuxNs549.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.logDef_47 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y)
    (hy : AuxNs3783 y 1 R) : -d.aux_sym_7532 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * aux_sym_2804 y.aux_sym_2728 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have aux_sym_9577 : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨aux_sym_9577.ne'⟩
  have aux_sym_10729 : (1 : ℝ) ≤ B := Nat.one_le_cast.2 aux_sym_9577
  have a0 : 0 ≤ a := (AuxNs549.aux_sym_1094 ν c ⟨0, aux_sym_9577⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have aux_sym_755 : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_step_39726 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow aux_sym_10729 (by norm_num)
  have h_step_26419 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le aux_sym_10729 (by norm_num)
  have h_step_27130 : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le aux_sym_10729 (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at aux_sym_755 h_step_39726 h_step_26419 h_step_27130 ⊢
  have n0 : 0 ≤ aux_sym_2804 y.aux_sym_2728 := aux_sym_6881 _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have aux_sym_7579 : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := AuxNs549.le_of_finset_lem_72 d ν c hs .univ aux_sym_10730
    rw [AuxNs549.aux_eq_lem_5131] at hp
    have nR : aux_sym_2804 y.aux_sym_2728 ≤ R := AuxNs549.aux_le_lem_3027 (AuxNs549.aux_sym_1852 A) R.cast_nonneg hy
    have aux_sym_5420 : a * aux_sym_2804 y.aux_sym_2728 ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul h_step_27130 aux_sym_5420 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * aux_sym_2804 y.aux_sym_2728 := by positivity
    nlinarith
  · push Not at small
    have := log_le_of_finset_lem_3 d ν c hI fixed hs hC₀ C0 h_step_39726 aux_sym_755 h_step_26419 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) aux_sym_10730 hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * aux_sym_2804 y.aux_sym_2728 := by positivity
    nlinarith

end Helpers

theorem eventually_filter_lem_21 : ∀ᶠ C in atTop, d.distLogFinsetDef_2 C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.aux_decl_805.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R aux_sym_10730 hy
  rw [← AuxNs549.aux_eq_lem_11089 d ν g⁻¹ aux_sym_10730, ← AuxNs549.aux_eq_lem_4066 g⁻¹ y]
  refine bound d (AuxNs549.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (AuxNs549.aux_eq_lem_6145 ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (aux_sym_10730.aux_sym_192 g⁻¹)
    (AuxNs549.aux_lem_4672 g⁻¹ (aux_iff_lem_984.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end AuxNs273
end aux_sym_4249
