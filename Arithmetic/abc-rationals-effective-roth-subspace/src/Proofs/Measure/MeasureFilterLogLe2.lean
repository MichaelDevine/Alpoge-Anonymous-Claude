import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureEventuallyFilterLe13
import Proofs.Measure.MeasureFilterDist14
import Proofs.Measure.MeasureFilterNorm2
import Proofs.Measure.MeasureMatrixTendstoDefs2

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs4465
open aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs549
open aux_sym_4249.AuxNs549
private theorem aux_le_lem_2285 {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_step_2350 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_step_31829 : 0 < β := one_pos.trans_le hβ
  have h_step_25883 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have aux_sym_5421 : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have aux_sym_4326 : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_le_lem_621 {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem aux_lem_12733 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : aux_sym_10033.AuxNs2652 y R) : AuxNs3783 y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (aux_iff_lem_984.2 h).2⟩
  have aux_sym_3759 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have aux_sym_1626 : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ aux_sym_3759, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ aux_sym_3759]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, aux_sym_1626]

variable {A : aux_sym_279} (d : AuxNs273 A) (ν : A.AuxNs3) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem log_le_of_finset_lem_3 [NeZero B] {I : Fin B → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.logDef_47 C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (h_step_26419 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y R) :
    -d.aux_sym_7532 ν y ≤ 3 * β * a * aux_sym_2804 y.aux_sym_2728 + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have aux_sym_10729 : (1 : ℝ) ≤ B := hβ.trans h_step_26419
  have h_step_9244 := log_le_lem_621 hR aux_sym_10729 ha
  have aux_sym_8482 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have h_step_2072 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have aux_sym_10678 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have aux_sym_3129 := aux_sym_6881 y.aux_sym_2728
  set ϱ := aux_sym_2804 y.aux_sym_2728 + a⁻¹ with h_step_2350
  have h_step_47705 : a * ϱ = a * aux_sym_2804 y.aux_sym_2728 + 1 := by rw [h_step_2350]; field_simp
  have h_step_10721 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_step_25883 : 0 < Λ := by positivity
  have h_step_7407 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ h_step_10721]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [h_step_47705]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := aux_sym_385 d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) h_step_25883 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ aux_sym_10678).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left h_step_9244 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left h_step_7407 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left aux_sym_8482 (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨aux_sym_10730, by rw [range]; exact aux_lem_12733 hN hy⟩
  have total := aux_le_lem_2285 hβ hB (by positivity) h_step_10721 (by positivity) hΛ ht
  have penalty : Λ / 2 * aux_sym_2804 y.aux_sym_2728 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have aux_sym_5108 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * aux_sym_2804 y.aux_sym_2728 + 1) := by rw [h_step_47705]
  linarith

private theorem aux_le_lem_8464 [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y R) : -d.aux_sym_7532 ν y ≤ B * R := by
  have a0 : 0 ≤ a := (aux_sym_1094 ν c 0).trans (size_le 0)
  have le := le_of_finset_lem_72 d ν c size_le .univ aux_sym_10730
  have range := aux_le_lem_3027 (aux_sym_1852 A) R.cast_nonneg (aux_iff_lem_984.2 hy)
  rw [aux_eq_lem_5131] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset aux_sym_247}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ aux_sym_472 (aux_sym_3124 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.logDef_47 C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y)
    (hy : aux_sym_10033.AuxNs2652 y R) : -d.aux_sym_7532 ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * aux_sym_2804 y.aux_sym_2728 + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (aux_sym_1094 ν c 0).trans (size_le 0)
  have aux_sym_10729 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow aux_sym_10729 (by norm_num)
  have h_step_26419 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_10729 (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have h_step_27130 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_10729 (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have aux_sym_8482 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have aux_sym_3129 := aux_sym_6881 y.aux_sym_2728
  have aux_sym_2246 : 2 ≤ C := by linarith
  rw [two] at h_step_27130 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.aux_sym_7532 ν y ≤ B * R := aux_le_lem_8464 d ν c size_le small aux_sym_10730 hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (log_le_of_finset_lem_3 d ν c hI fixed size_le hC₀ C0 hβ four h_step_26419 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) aux_sym_10730 hy).trans ?_
    gcongr
    norm_num
end AuxNs549

namespace AuxNs273
open aux_sym_4249.AuxNs273
variable {A : aux_sym_279} (d : AuxNs273 A)

theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_6689 {C₀ C : ℝ} (box : d.logDef_47
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.distLogFinsetDef_2 C := by
  intro B I g ν c a hI fixed size_le y R aux_sym_10730 hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← AuxNs549.aux_eq_lem_11089 d ν g⁻¹ aux_sym_10730, ← AuxNs549.aux_eq_lem_4066 g⁻¹ y]
  refine AuxNs549.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (AuxNs549.aux_eq_lem_6145 ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (aux_sym_10730.aux_sym_192 g⁻¹) (aux_iff_lem_984.1 (AuxNs549.aux_lem_4672 g⁻¹ (aux_iff_lem_984.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_32145 {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.distLogFinsetDef_2 C :=
  aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_6689 d (box :=
      aux_sym_4781.AuxNs2032.AuxNs4465.aux_lem_18495 d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end AuxNs273
end aux_sym_4781.AuxNs2032.AuxNs4465
