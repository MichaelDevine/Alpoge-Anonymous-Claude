module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
open Finset

def sumDef_162 (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def auxDef_8631 (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def aux_sym_5568 (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def auxDef_8181 (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def aux_decl_577 (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then auxDef_8631 γ k l u v * m ^ l * t ^ (k + l) else 0

theorem aux_eq_lem_9504 (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    auxDef_8631 γ 0 0 u v = sumDef_162 γ u v := by
  simp [auxDef_8631, sumDef_162]

theorem sum_eq_lem_714 {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_mem_lem_5 (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    sumDef_162 γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, auxDef_8631 γ k l u v * a ^ k * b ^ l := by
  unfold sumDef_162 auxDef_8631
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [sum_eq_lem_714 (mem_range.1 hi), sum_eq_lem_714 (mem_range.1 hj), mul_assoc,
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

theorem aux_eq_zero_lem_2053 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : aux_sym_5568 γ W) {k l : ℕ}
    (aux_sym_8910 : W < 12 * k + 18 * l) (u v : ℝ) : auxDef_8631 γ k l u v = 0 := by
  unfold auxDef_8631
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem aux_le_lem_4876 (γ : ℕ → ℕ → ℝ) : 0 ≤ auxDef_8181 γ := by
  unfold auxDef_8181
  positivity

theorem aux_le_lem_764 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : aux_sym_5568 γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (aux_sym_6589 : |v| ≤ K * s ^ 18) :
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
  have aux_sym_514 : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) aux_sym_6589 _
  have aux_sym_5082 : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have aux_sym_7598 : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have aux_sym_903 : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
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
        rw [aux_sym_903]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem aux_le_lem_4590 {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : aux_sym_5568 γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (aux_sym_6589 : |v| ≤ K * s ^ 18) :
    |auxDef_8631 γ k l u v| ≤ auxDef_8181 γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold auxDef_8631 auxDef_8181
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact aux_le_lem_764 h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu aux_sym_6589

theorem aux_le_lem_10677 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : aux_sym_5568 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (aux_sym_6589 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |auxDef_8631 γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then auxDef_8631 γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      auxDef_8181 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h_step_14704 : 0 ≤ L := by linarith
  have hB := aux_le_lem_4876 γ
  have hR : 0 ≤ auxDef_8181 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases aux_sym_8910 : k + l < N
  · simp only [aux_sym_8910, ↓reduceIte]
    have hz : auxDef_8631 γ k l u v * t ^ k * (m * t) ^ l -
        auxDef_8631 γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [aux_sym_8910, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [aux_eq_zero_lem_2053 h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := aux_le_lem_4590 h k l hK hs hu aux_sym_6589
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have aux_sym_4200 : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |auxDef_8631 γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |auxDef_8631 γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (auxDef_8181 γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = auxDef_8181 γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [aux_sym_4200]

theorem aux_le_lem_7331 {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : aux_sym_5568 γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (aux_sym_6589 : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |sumDef_162 γ (u + t) (v + m * t) - aux_decl_577 γ N u v m t| ≤
      20 * auxDef_8181 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [sum_mem_lem_5]
  unfold aux_decl_577
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (auxDef_8631 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then auxDef_8631 γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |auxDef_8631 γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then auxDef_8631 γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          auxDef_8181 γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          aux_le_lem_10677 h hN hK hL hs hu aux_sym_6589 hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem aux_eq_lem_9279 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    aux_decl_577 γ 1 u v m t = sumDef_162 γ u v := by
  simp [aux_decl_577, sum_range_succ, aux_eq_lem_9504]

theorem aux_lem_18934 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    aux_decl_577 γ 2 u v m t =
      sumDef_162 γ u v + (auxDef_8631 γ 1 0 u v + auxDef_8631 γ 0 1 u v * m) * t := by
  simp [aux_decl_577, sum_range_succ, aux_eq_lem_9504]
  ring

theorem aux_lem_4270 (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    aux_decl_577 γ 3 u v m t =
      sumDef_162 γ u v + (auxDef_8631 γ 1 0 u v + auxDef_8631 γ 0 1 u v * m) * t +
        (auxDef_8631 γ 2 0 u v + auxDef_8631 γ 1 1 u v * m + auxDef_8631 γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [aux_decl_577, sum_range_succ, aux_eq_lem_9504]
  ring

theorem aux_eq_lem_13903 (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    sumDef_162 (γ + δ) u v = sumDef_162 γ u v + sumDef_162 δ u v := by
  simp only [sumDef_162, Pi.add_apply, add_mul, sum_add_distrib]

theorem aux_eq_lem_5305 (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    auxDef_8631 (γ + δ) k l u v = auxDef_8631 γ k l u v + auxDef_8631 δ k l u v := by
  simp only [auxDef_8631, Pi.add_apply, add_mul, sum_add_distrib]

theorem aux_sym_5568.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : aux_sym_5568 γ W) (hδ : aux_sym_5568 δ W) :
    aux_sym_5568 (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem aux_sym_5568.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : aux_sym_5568 γ W) (hW : W ≤ W') :
    aux_sym_5568 γ W' :=
  fun i j hij => (h i j hij).trans hW

end aux_sym_5167.AuxNs288.AuxNs4518.AuxNs2855
