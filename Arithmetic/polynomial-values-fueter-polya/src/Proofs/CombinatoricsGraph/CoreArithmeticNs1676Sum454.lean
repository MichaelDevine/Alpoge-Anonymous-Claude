module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676
open Finset

def sumDef_454 (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def absDef_358 (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def CombinatoricsGraphNs552 (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def cardSuppSumDef (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def core_arithmetic_eq_lem_5814 (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then absDef_358 γ k l u v * m ^ l * t ^ (k + l) else 0

theorem combinatorics_graph_eq_lem_3520 (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    absDef_358 γ 0 0 u v = sumDef_454 γ u v := by
  simp [absDef_358, sumDef_454]

theorem sum_mem_lem_1664 {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_mem_lem_150 (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    sumDef_454 γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, absDef_358 γ k l u v * a ^ k * b ^ l := by
  unfold sumDef_454 absDef_358
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [sum_mem_lem_1664 (mem_range.1 hi), sum_mem_lem_1664 (mem_range.1 hj), mul_assoc,
          sum_mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ i ∈ range 5, ∑ k ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ l ∈ range 4, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ l ∈ range 4, ∑ i ∈ range 5, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]

theorem combinatorics_graph_eq_zero_lem_604 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : CombinatoricsGraphNs552 γ W) {k l : ℕ}
    (artin_galois_exists_lem_838 : W < 12 * k + 18 * l) (u v : ℝ) : absDef_358 γ k l u v = 0 := by
  unfold absDef_358
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem abs_le_lem_1102 (γ : ℕ → ℕ → ℝ) : 0 ≤ cardSuppSumDef γ := by
  unfold cardSuppSumDef
  positivity

theorem abs_le_lem_190 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : CombinatoricsGraphNs552 γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (core_arithmetic_eq_lem_15176 : |v| ≤ K * s ^ 18) :
    |γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)| ≤
      |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by positivity
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simpa [Nat.choose_eq_zero_of_lt hk] using hR
  by_cases hl : j < l
  · simpa [Nat.choose_eq_zero_of_lt hl] using hR
  have hc1 : (i.choose k : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i k
  have norm_le_lem_26 : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) core_arithmetic_eq_lem_15176 _
  have witt_subspace_eq_lem_1574 : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have artin_galois_eq_lem_7136 : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have prod_prop_lem : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
      K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
  calc |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * |u| ^ (i - k) * |v| ^ (j - l)
      = |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * (|u| ^ (i - k) * |v| ^ (j - l)) := by
        ring
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * ((K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l)) := by
        gcongr
    _ = |γ i j| * 2 ^ i * 2 ^ j * (K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l))) := by
        rw [prod_prop_lem]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem abs_le_lem_1038 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : CombinatoricsGraphNs552 γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (core_arithmetic_eq_lem_15176 : |v| ≤ K * s ^ 18) :
    |absDef_358 γ k l u v| ≤ cardSuppSumDef γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold absDef_358 cardSuppSumDef
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact abs_le_lem_190 h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu core_arithmetic_eq_lem_15176

theorem abs_le_lem_2460 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : CombinatoricsGraphNs552 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (core_arithmetic_eq_lem_15176 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |absDef_358 γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then absDef_358 γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      cardSuppSumDef γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h_le_hyp_4022 : 0 ≤ L := by linarith
  have hB := abs_le_lem_1102 γ
  have hR : 0 ≤ cardSuppSumDef γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases artin_galois_exists_lem_838 : k + l < N
  · simp only [artin_galois_exists_lem_838, ↓reduceIte]
    have hz : absDef_358 γ k l u v * t ^ k * (m * t) ^ l -
        absDef_358 γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [artin_galois_exists_lem_838, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [combinatorics_graph_eq_zero_lem_604 h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := abs_le_lem_1038 h k l hK hs hu core_arithmetic_eq_lem_15176
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have matrix_linear_eq_lem_5150 : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |absDef_358 γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |absDef_358 γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (cardSuppSumDef γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = cardSuppSumDef γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [matrix_linear_eq_lem_5150]

theorem abs_le_lem_1660 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : CombinatoricsGraphNs552 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (core_arithmetic_eq_lem_15176 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |sumDef_454 γ (u + t) (v + m * t) - core_arithmetic_eq_lem_5814 γ N u v m t| ≤
      20 * cardSuppSumDef γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [sum_mem_lem_150]
  unfold core_arithmetic_eq_lem_5814
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (absDef_358 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then absDef_358 γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |absDef_358 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then absDef_358 γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          cardSuppSumDef γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          abs_le_lem_2460 h hN hK hL hs hu core_arithmetic_eq_lem_15176 hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem combinatorics_graph_eq_lem_3412 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    core_arithmetic_eq_lem_5814 γ 1 u v m t = sumDef_454 γ u v := by
  simp [core_arithmetic_eq_lem_5814, sum_range_succ, combinatorics_graph_eq_lem_3520]

theorem combinatorics_graph_eq_lem_3472 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    core_arithmetic_eq_lem_5814 γ 2 u v m t =
      sumDef_454 γ u v + (absDef_358 γ 1 0 u v + absDef_358 γ 0 1 u v * m) * t := by
  simp [core_arithmetic_eq_lem_5814, sum_range_succ, combinatorics_graph_eq_lem_3520]
  ring

theorem combinatorics_graph_eq_lem_712 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    core_arithmetic_eq_lem_5814 γ 3 u v m t =
      sumDef_454 γ u v + (absDef_358 γ 1 0 u v + absDef_358 γ 0 1 u v * m) * t +
        (absDef_358 γ 2 0 u v + absDef_358 γ 1 1 u v * m + absDef_358 γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [core_arithmetic_eq_lem_5814, sum_range_succ, combinatorics_graph_eq_lem_3520]
  ring

theorem combinatorics_graph_eq_lem_5290 (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    sumDef_454 (γ + δ) u v = sumDef_454 γ u v + sumDef_454 δ u v := by
  simp only [sumDef_454, Pi.add_apply, add_mul, sum_add_distrib]

theorem combinatorics_graph_eq_lem_1918 (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    absDef_358 (γ + δ) k l u v = absDef_358 γ k l u v + absDef_358 δ k l u v := by
  simp only [absDef_358, Pi.add_apply, add_mul, sum_add_distrib]

theorem CombinatoricsGraphNs552.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : CombinatoricsGraphNs552 γ W) (hδ : CombinatoricsGraphNs552 δ W) :
    CombinatoricsGraphNs552 (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem CombinatoricsGraphNs552.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : CombinatoricsGraphNs552 γ W) (hW : W ≤ W') :
    CombinatoricsGraphNs552 γ W' :=
  fun i j hij => (h i j hij).trans hW

end Arithmetic2.Deduction.BinaryValues.CoreArithmeticNs1676
