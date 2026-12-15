module
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076Part5
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureExistsPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_940 (C₁ : ℝ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊ := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 C₁ (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 C₁),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h_log_le_hyp_1168 hC matrix_eq_zero_lem_168 ht
  have hN : 4 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ ⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))]
  have det_eq_lem_278 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 h_log_le_hyp_1168
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4098 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 5 ≤ ⌈(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ⌉₊ ∧ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ ≤ ⌈(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ⌉₊ ∧
    (⌈(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ⌉₊ : ℝ) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 5 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ht
  have h : 5 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ by linarith)]⟩
def _root_.Arithmetic2.ConvexMeasureBoxNs.tendstoDef (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) + r * ((Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6) + 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1844 {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k r : ℝ, 0 < k → k ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ →
    r ≤ 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) → k * (Arithmetic2.ConvexMeasureBoxNs.tendstoDef s κ k r + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6)) ≤ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2142,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 ((928 * √n) ^ 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2282 n),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk core_arithmetic_eq_lem_17526 hr
  have ht₀ : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 :=
    calc k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ κ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹) ^ κ * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := by rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504]; ring
      _ = 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6) ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6) + 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) + k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 4 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (2 * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s))) :=
    calc (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 4 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (Arithmetic2.ConvexMeasureBoxNs.tendstoDef s κ k r + (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6)) = k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5) + k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6) +
        r * (k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 6) + 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) + k * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (κ + 5)) := by
        rw [Arithmetic2.ConvexMeasureBoxNs.tendstoDef, show (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 from rfl]
        generalize (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 + 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 + 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 + 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) + 2 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 5 + 20 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 4 + 10 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s))) := by field_simp; ring
    _ ≤ 58 * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s))) := by linarith
    _ = √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / (16 * √n * √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * (928 * √n / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_998 (a : ℕ) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k r : ℝ, (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) →
    r * (1 / k) ≤ 1 / 2 ∧ Arithmetic2.ConvexMeasureBoxNs.tendstoDef s (a + 3) k r + r * (1 / k) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2142,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_116 26 0 (a + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ h_step_hyp_31432 k r hk hr₀ hr
  have ht₀ : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by linarith
  have hu : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) := by rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have core_arithmetic_eq_lem_15176 := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 := pow_le_one₀ (show 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ by positivity) hu
    have h₁ : 2 * (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) / k ≤ 2 * 1 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at h_step_hyp_31432
    calc Arithmetic2.ConvexMeasureBoxNs.tendstoDef s (a + 3) k r + r * (1 / k) * √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) + 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * ((Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) +
          2 * 1 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) + (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3)) + 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold Arithmetic2.ConvexMeasureBoxNs.tendstoDef
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 3) := by field_simp; ring
      _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a := h_step_hyp_31432.trans (anti (by omega))
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_80 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₁ : ℝ)] (h_le_hyp_4588 : c + c' + 6 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8,
    s.lam ^ c + s.lam ^ c' + (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * (n * (s.CoreArithmeticNs2686 n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 (n * ((n + 4) * C₀ + 22)) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_126 n C₀) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 6 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 (4 * n * C₁) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_314 n C₁) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 1 (c + c' + 1 + 2 + 1 + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨h_step_hyp_52592, hΔ, _⟩ hn core_arithmetic_eq_lem_23628 hC hM ⟨ht, core_arithmetic_prop_lem_1342, _⟩ matrix_eq_zero_lem_168
  clear h_le_hyp_4588
  have hl : 2 ≤ s.lam := ht.trans core_arithmetic_prop_lem_1342
  rw [pow_one] at hn core_arithmetic_eq_lem_23628 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.CoreArithmeticNs2686 n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * (n * (s.CoreArithmeticNs2686 n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [convex_measure_le_lem hl c c', convex_measure_le_lem hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108 s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
