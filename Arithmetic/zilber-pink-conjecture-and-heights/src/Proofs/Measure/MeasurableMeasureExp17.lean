module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureZmodDistLe75

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

namespace MeasurableMeasureNs49

theorem aux_lem_710 {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) :
    AuxNs5949 n (aux_sym_55 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold aux_sym_55
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold aux_sym_55
    split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · simp
  · unfold aux_sym_55
    split_ifs with h1 h2 h2 <;> first | exact le_rfl | omega | exact zero_le _ | simp
  · unfold aux_sym_55
    simp [show ¬ m < j by omega]

theorem aux_le_lem_7907 (g : aux_sym_6503) {i i' : ℕ} (h : i < i') :
    g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have h1 : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 g.fld_2681.le)) g.fld_2271.le

theorem aux_eq_lem_7828 (g : aux_sym_6503) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') :
    i = i' := by
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · linarith [h.2, h'.1, aux_le_lem_7907 g hlt]
  · linarith [h.1, h'.2, aux_le_lem_7907 g hlt]

theorem finset_sum_lt_lem_15 (b : ℕ → ℝ) (m : ℕ) : ∀ n, ∑ j ∈ Finset.range n,
    (if m < j + 1 then b j - b (j + 1) else 0) = b (min m n) - b n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, finset_sum_lt_lem_15 b m n]
    by_cases h : m < n + 1
    · simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]; ring
    · simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem aux_le_lem_1870 {T : ℝ} {n K N : ℕ} (hT : 100 ≤ T) (hn : (n : ℝ) ≤ T) (hK : (K : ℝ) ≤ T)
    (hN : N = n * K + 1) : (1 : ℝ) ≤ N ∧ (N : ℝ) ≤ 2 * T ^ 2 := by
  have aux_sym_3331 : (N : ℝ) = n * K + 1 := by rw [hN]; push_cast; ring
  have h_step_41092 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h0K : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  rw [aux_sym_3331]
  constructor
  · nlinarith [mul_nonneg h_step_41092 h0K]
  · nlinarith [mul_le_mul hn hK h0K (by linarith)]

theorem log_le_lem_69 {T S : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (hS1 : 1 ≤ S) (hS2 : S ≤ T ^ (d + 3)) :
    0 ≤ Real.log (2 * S * T ^ (c₁ + 4)) ∧ Real.log (2 * S * T ^ (c₁ + 4)) ≤ T ^ (d + c₁ + 8) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h1 : (1 : ℝ) ≤ T ^ (c₁ + 4) := one_le_pow₀ aux_sym_9572
  have aux_sym_1386 : 1 ≤ 2 * S * T ^ (c₁ + 4) := by nlinarith
  refine ⟨Real.log_nonneg aux_sym_1386, ?_⟩
  calc Real.log (2 * S * T ^ (c₁ + 4)) ≤ 2 * S * T ^ (c₁ + 4) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    _ ≤ 2 * T ^ (d + 3) * T ^ (c₁ + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * T ^ (d + c₁ + 7) := by ring
    _ ≤ T * T ^ (d + c₁ + 7) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ (d + c₁ + 8) := by ring

theorem aux_le_lem_1949 {T β N S L : ℝ} {d c₁ : ℕ} (hT : 100 ≤ T) (h_step_10953 : 1 ≤ β) (aux_sym_6804 : 0 ≤ N) (hN2 : N ≤ 2 * T ^ 2)
    (h_step_39316 : 0 ≤ S) (hS2 : S ≤ T ^ (d + 3)) (h_step_14704 : 0 ≤ L) (hL : L ≤ T ^ (d + c₁ + 8)) :
    0 ≤ N * (β * T * T ^ d) + 2000 * N * S * L ∧
      N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 16) := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_45916 : (0 : ℝ) < β := by linarith
  have mono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_6656 : N * (β * T * T ^ d) ≤ β * T ^ (2 * d + c₁ + 15) := by
    calc N * (β * T * T ^ d) ≤ (2 * T ^ 2) * (β * T * T ^ d) :=
          mul_le_mul_of_nonneg_right hN2 (by positivity)
      _ = β * (2 * T ^ (d + 3)) := by ring
      _ ≤ β * (T * T ^ (d + 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h_step_45916.le
      _ = β * T ^ (d + 4) := by ring
      _ ≤ β * T ^ (2 * d + c₁ + 15) := mul_le_mul_of_nonneg_left (mono _ _ (by omega)) h_step_45916.le
  have h_step_43708 : 2000 * N * S * L ≤ T ^ (2 * d + c₁ + 15) := by
    calc 2000 * N * S * L ≤ 2000 * (2 * T ^ 2) * T ^ (d + 3) * T ^ (d + c₁ + 8) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) hS2 h_step_39316 (by positivity))
            hL h_step_14704 (by positivity)
      _ = 4000 * T ^ (2 * d + c₁ + 13) := by ring
      _ ≤ T ^ 2 * T ^ (2 * d + c₁ + 13) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = T ^ (2 * d + c₁ + 15) := by ring
  have h3 : T ^ (2 * d + c₁ + 15) ≤ β * T ^ (2 * d + c₁ + 15) := le_mul_of_one_le_left (by positivity) h_step_10953
  refine ⟨by positivity, ?_⟩
  calc N * (β * T * T ^ d) + 2000 * N * S * L ≤ β * T ^ (2 * d + c₁ + 15) * 2 := by linarith
    _ ≤ β * T ^ (2 * d + c₁ + 15) * T := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = β * T ^ (2 * d + c₁ + 16) := by ring

theorem sqrt_le_lem_9 {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.binEntropy x ≤ 2 * Real.sqrt x + x := by
  rcases h0.eq_or_lt with h | hx
  · rw [← h]; simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  have hr0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hrx : Real.sqrt x ^ 2 = x := Real.sq_sqrt h0
  have hA : -x * Real.log x ≤ 2 * Real.sqrt x := by
    have hl : Real.log x = 2 * Real.log (Real.sqrt x) := by
      conv_lhs => rw [← hrx]
      rw [Real.log_pow]; push_cast; ring
    have aux_sym_7560 : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr0)
    rw [Real.log_inv] at aux_sym_7560
    have hm : Real.sqrt x ^ 2 * (Real.sqrt x)⁻¹ = Real.sqrt x := by field_simp
    have hk := mul_le_mul_of_nonneg_left aux_sym_7560 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x ^ 2)
    have hx' : -x * (2 * Real.log (Real.sqrt x)) = 2 * Real.sqrt x ^ 2 * -Real.log (Real.sqrt x) := by
      rw [hrx]; ring
    rw [hl, hx']
    nlinarith [sq_nonneg (Real.sqrt x)]
  have hB : -(1 - x) * Real.log (1 - x) ≤ x := by
    have h1x : 0 < 1 - x := by linarith
    have h_step_20277 : 1 - x ≠ 0 := h1x.ne'
    have aux_sym_7560 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
    rw [Real.log_inv] at aux_sym_7560
    have hk := mul_le_mul_of_nonneg_left aux_sym_7560 h1x.le
    have e : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
      field_simp
      ring
    nlinarith
  linarith

theorem aux_le_lem_9878 {T τ τ' : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ τ')
    (hτ' : τ' = (T ^ (4 * c₁ + 4))⁻¹) : 4 * aux_sym_2300 (τ + τ') T ≤ (T ^ c₁)⁻¹ / 4 := by
  have aux_sym_4786 : 0 < T := by linarith
  set t := T⁻¹ with ht
  have aux_sym_9449 : 0 < t := inv_pos.2 aux_sym_4786
  have htT : t * T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have aux_sym_799 : t ≤ 1 / 100 := by nlinarith
  set s := t ^ c₁ with hs
  have hs0 : 0 < s := pow_pos aux_sym_9449 _
  have hs1 : s ≤ 1 := pow_le_one₀ aux_sym_9449.le (by linarith)
  have h_step_53037 : (T ^ c₁)⁻¹ = s := by rw [hs, ht, inv_pow]
  have h_step_33988 : τ' = (s ^ 2 * t ^ 2) ^ 2 := by rw [hτ', ← inv_pow, hs, ht]; ring
  rw [h_step_53037]
  set x := τ + τ' with hx
  set u := s ^ 2 * t ^ 2 with hu
  have aux_sym_4050 : t ^ 2 ≤ 1 / 10000 := by nlinarith
  have hu0 : 0 < u := by positivity
  have h_step_35209 : u ≤ s ^ 2 / 10000 := by
    have := mul_le_mul_of_nonneg_left aux_sym_4050 (by positivity : (0 : ℝ) ≤ s ^ 2)
    rw [hu]; linarith
  have aux_sym_4074 : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hu1 : u ≤ 1 / 10000 := by nlinarith
  have h_step_42496 : 0 < τ' := by rw [h_step_33988]; positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 * u ^ 2 := by linarith
  have aux_sym_5336 : u ^ 2 ≤ u := by nlinarith
  have hx1 : x < 1 := by nlinarith
  have h_step_24100 := sqrt_le_lem_9 hx0 hx1
  have hsq : Real.sqrt x ≤ 2 * u := by
    rw [show 2 * u = Real.sqrt ((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_step_14262 : x * T ≤ 2 * s ^ 4 * t ^ 3 := by
    have h1 : x * T ≤ 2 * u ^ 2 * T := mul_le_mul_of_nonneg_right hx2 aux_sym_4786.le
    have h2 : 2 * u ^ 2 * T = 2 * s ^ 4 * t ^ 3 * (t * T) := by rw [hu]; ring
    rw [h2, htT, mul_one] at h1
    exact h1
  have aux_sym_5555 : s ^ 4 * t ^ 3 ≤ u := by
    have h1 : s ^ 2 * t ≤ 1 := by nlinarith
    have h2 : s ^ 4 * t ^ 3 = u * (s ^ 2 * t) := by rw [hu]; ring
    rw [h2]; nlinarith
  have h_step_3470 : Real.binEntropy x + x * T ≤ (s / 16) ^ 2 := by
    have h_step_16852 : (s / 16) ^ 2 = s ^ 2 / 256 := by ring
    rw [h_step_16852]; linarith
  have hf : aux_sym_2300 x T ≤ s / 16 := by
    unfold aux_sym_2300
    rw [show s / 16 = Real.sqrt ((s / 16) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_step_3470
  linarith

end MeasurableMeasureNs49

end aux_sym_9833
