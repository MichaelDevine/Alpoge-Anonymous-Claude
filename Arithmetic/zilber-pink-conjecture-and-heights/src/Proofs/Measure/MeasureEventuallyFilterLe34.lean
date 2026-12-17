module
public import Proofs.Measure.MeasureEventuallyFilter29
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilter15
public import Proofs.Measure.MeasureEventuallyFilterLe47

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs284
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_20 (C₁ : ℝ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊ := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_5,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 C₁ (aux_sym_5167.aux_sym_2357.aux_le_lem_3223 C₁),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h_step_53267 hC aux_sym_5952 ht
  have hN : 4 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ ⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s))]
  have aux_sym_8482 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) + (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 h_step_53267
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_63 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 5 ≤ ⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ⌉₊ ∧ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ ≤ ⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ⌉₊ ∧
    (⌈(aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ⌉₊ : ℝ) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ := by
  filter_upwards [aux_sym_5167.aux_sym_2357.aux_lem_1510 5 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ht
  have h : 5 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ by linarith)]⟩
def _root_.aux_sym_5167.aux_sym_2357.aux_decl_302 (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) + r * ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6) + 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5))
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_30 {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k r : ℝ, 0 < k → k ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ →
    r ≤ 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) → k * (aux_sym_5167.aux_sym_2357.aux_decl_302 s κ k r + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6)) ≤ √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / (16 * √n * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_35,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 ((928 * √n) ^ 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_5657 n),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk aux_sym_7550 hr
  have ht₀ : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 :=
    calc k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ κ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹) ^ κ * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 := by rw [aux_sym_5167.aux_sym_2357.aux_sym_5656]; ring
      _ = 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6) ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6) + 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) + k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 4 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (2 * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s))) :=
    calc (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 4 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (aux_sym_5167.aux_sym_2357.aux_decl_302 s κ k r + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6)) = k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5) + k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6) +
        r * (k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 6) + 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) + k * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5)) := by
        rw [aux_sym_5167.aux_sym_2357.aux_decl_302, show (aux_sym_5167.aux_sym_2357.aux_sym_36 s) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 from rfl]
        generalize (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 + 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 + 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 + 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 2 * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) + 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 5 + 20 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ^ 4 + 10 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s))) := by field_simp; ring
    _ ≤ 58 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s))) := by linarith
    _ = √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / (16 * √n * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) * (928 * √n / √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(aux_sym_5167.aux_sym_2357.aux_decl_268 s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_21 (a : ℕ) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k r : ℝ, (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) →
    r * (1 / k) ≤ 1 / 2 ∧ aux_sym_5167.aux_sym_2357.aux_decl_302 s (a + 3) k r + r * (1 / k) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_35,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 26 0 (a + 2) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h_step_27729 k r hk hr₀ hr
  have ht₀ : 0 < (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith
  have hu : (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) := by rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have aux_sym_6589 := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by rw [aux_sym_5167.aux_sym_2357.aux_sym_5656]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) b ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 := pow_le_one₀ (show 0 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ by positivity) hu
    have h₁ : 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k ≤ 2 * 1 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h_step_27729
    calc aux_sym_5167.aux_sym_2357.aux_decl_302 s (a + 3) k r + r * (1 / k) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) + 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) +
          2 * 1 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) + (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3)) + 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold aux_sym_5167.aux_sym_2357.aux_decl_302
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a + 3) := by field_simp; ring
      _ ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a := h_step_27729.trans (anti (by omega))
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_37 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] (h_step_16647 : c + c' + 6 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
    s.lam ^ c + s.lam ^ c' + (aux_sym_5167.aux_sym_2357.AuxNs336 s) * (n * (s.AuxNs4597 n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (aux_sym_5167.aux_sym_2357.AuxNs336 s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_43,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 (n * ((n + 4) * C₀ + 22)) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_315 n C₀) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 6 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 (4 * n * C₁) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_728 n C₁) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 1 (c + c' + 1 + 2 + 1 + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 4 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨h_step_46560, hΔ, _⟩ hn aux_sym_10106 hC hM ⟨ht, aux_sym_3877, _⟩ aux_sym_5952
  clear h_step_16647
  have hl : 2 ≤ s.lam := ht.trans aux_sym_3877
  rw [pow_one] at hn aux_sym_10106 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.AuxNs4597 n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (aux_sym_5167.aux_sym_2357.AuxNs336 s) * (n * (s.AuxNs4597 n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [aux_le_lem_10 hl c c', aux_le_lem_10 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (aux_sym_5167.aux_sym_2357.AuxNs336 s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end aux_sym_4249.aux_sym_1256.AuxNs284
