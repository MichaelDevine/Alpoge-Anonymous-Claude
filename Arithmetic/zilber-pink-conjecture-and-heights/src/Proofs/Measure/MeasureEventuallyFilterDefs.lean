module
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodEventuallyLe9
public import Proofs.Measure.MeasureZmodEventuallyDefs10

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
structure _root_.aux_sym_5167.aux_sym_2357.AuxNs6177 (s : Sc) : Prop where
  t : 100 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)
  lam : 100 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_lem_20 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, aux_sym_5167.aux_sym_2357.AuxNs6177 s := by
  filter_upwards [aux_sym_5167.aux_sym_2357.aux_lem_1510 100 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 100 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace AuxNs6177
variable {s : Sc} (h : aux_sym_5167.aux_sym_2357.AuxNs6177 s)
include h
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_2130 : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith [h.t]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_8375 : 100 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by nlinarith [h.t]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_7269 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.aux_le_lem_8375]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_95 : 1 ≤ s.lam := by linarith [h.aux_sym_7269]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_9855 : 0 < s.lam := by linarith [h.aux_sym_7269]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_lt_lem_457 (a : ℕ) : 0 < (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := pow_pos (inv_pos.2 h.aux_sym_2130) a
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_lt_lem_822 (c : ℕ) : 0 < s.aux_sym_1530 c := pow_pos (inv_pos.2 h.aux_sym_9855) c
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_9100 {a b : ℕ} (hab : a ≤ b) : (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.aux_sym_2130).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_7423 {a b : ℕ} (hab : a ≤ b) : s.aux_sym_1530 b ≤ s.aux_sym_1530 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.aux_sym_9855).le (inv_le_one_of_one_le₀ h.aux_sym_95) hab
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_8966 (c : ℕ) : s.aux_sym_1530 c ≤ 1 := h.aux_le_lem_7423 (Nat.zero_le c)
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_eq_lem_7246 : s.lam * s.aux_sym_1530 1 = 1 := by rw [Sc.aux_sym_1530, pow_one, mul_inv_cancel₀ h.aux_sym_9855.ne']
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_eq_lem_5516 (r a : ℕ) : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + r) = (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, aux_sym_5167.aux_sym_2357.aux_sym_5656, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.aux_sym_2130.ne', one_pow, mul_one]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_1042 (a : ℕ) : 100 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 1) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  rw [← h.aux_eq_lem_5516 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.aux_lt_lem_457 _).le
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_7001 {a b : ℕ} (hab : a < b) : 100 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.aux_le_lem_9100 hab) (by norm_num)) (h.aux_le_lem_1042 a)
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_10239 {a : ℕ} (ha : 0 < a) : 100 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a ≤ 1 := h.aux_le_lem_7001 ha
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_sym_32 {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.aux_sym_95 hab
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_lem_5955 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.aux_sym_7269 (pow_pos h.aux_sym_9855 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.aux_sym_32 hab
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_73 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.aux_sym_95
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_7807 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.aux_lem_5955 ha, h.aux_lem_5955 hb, h.aux_le_lem_73 m]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_10110 : 100 * (s.lam * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.aux_sym_9855]
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_6575 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.aux_sym_95.trans h.J) three_ne_zero
theorem _root_.aux_sym_5167.aux_sym_2357.AuxNs6177.aux_le_lem_6993 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.aux_sym_95]
end AuxNs6177
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_9 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k ≤ m,
    400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (aux_sym_5167.aux_sym_2357.aux_le_lem_2419 n C₀ hm),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.aux_sym_363 n C₀ := by
    have := Real.log_le_self (x := s.aux_sym_363 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.AuxNs4597 at this
    linarith
  have aux_sym_5406 : (1 : ℝ) ≤ s.aux_sym_363 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ ^ (m + 1) :=
    calc ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ * s.aux_sym_363 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.aux_sym_363 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.AuxNs4597 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.AuxNs4597
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by ring
    _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by rw [sq]; gcongr
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_3 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 1 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.AuxNs4597, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end aux_sym_4249.aux_sym_1256.AuxNs423
