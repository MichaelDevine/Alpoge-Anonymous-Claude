module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart17
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
structure _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 (s : Sc) : Prop where
  t : 100 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)
  lam : 100 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_328 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 100 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 100 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace ConvexMeasureConeNs24
variable {s : Sc} (h : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24 s)
include h
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_750 : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by linarith [h.t]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_3398 : 100 * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by nlinarith [h.t]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.matrix_linear_mem_of_mvpoly_poly_lem_134 : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.convex_measure_le_lem_3398]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.matrix_linear_le_lem_14 : 1 ≤ s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.tendsto_eventually_lem_46 : 0 < s.lam := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_lt_lem_126 (a : ℕ) : 0 < (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a := pow_pos (inv_pos.2 h.convex_measure_le_lem_750) a
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2670 (c : ℕ) : 0 < s.convexMeasureDef_126 c := pow_pos (inv_pos.2 h.tendsto_eventually_lem_46) c
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_3740 {a b : ℕ} (hab : a ≤ b) : (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.convex_measure_le_lem_750).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_3056 {a b : ℕ} (hab : a ≤ b) : s.convexMeasureDef_126 b ≤ s.convexMeasureDef_126 a :=
  pow_le_pow_of_le_one (inv_pos.2 h.tendsto_eventually_lem_46).le (inv_le_one_of_one_le₀ h.matrix_linear_le_lem_14) hab
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_3678 (c : ℕ) : s.convexMeasureDef_126 c ≤ 1 := h.convex_measure_le_lem_3056 (Nat.zero_le c)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_eq_lem_3304 : s.lam * s.convexMeasureDef_126 1 = 1 := by rw [Sc.convexMeasureDef_126, pow_one, mul_inv_cancel₀ h.tendsto_eventually_lem_46.ne']
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_1402 (r a : ℕ) : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + r) = (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a := by
  rw [Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.convex_measure_le_lem_750.ne', one_pow, mul_one]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_452 (a : ℕ) : 100 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) (a + 1) ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a := by
  rw [← h.convex_measure_le_lem_1402 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.convex_measure_lt_lem_126 _).le
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2836 {a b : ℕ} (hab : a < b) : 100 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) b ≤ (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.convex_measure_le_lem_3740 hab) (by norm_num)) (h.convex_measure_le_lem_452 a)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_4186 {a : ℕ} (ha : 0 < a) : 100 * (Arithmetic2.ConvexMeasureBoxNs.coreArithmeticDef_1504 s) a ≤ 1 := h.convex_measure_le_lem_2836 ha
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.artin_galois_le_of_nat_deg_lem {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.matrix_linear_le_lem_14 hab
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_766 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.matrix_linear_mem_of_mvpoly_poly_lem_134 (pow_pos h.tendsto_eventually_lem_46 a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.artin_galois_le_of_nat_deg_lem hab
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_26 (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.matrix_linear_le_lem_14
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_3190 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.convex_measure_le_lem_766 ha, h.convex_measure_le_lem_766 hb, h.convex_measure_le_lem_26 m]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_4136 : 100 * (s.lam * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.tendsto_eventually_lem_46]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.convex_measure_le_lem_2644 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.matrix_linear_le_lem_14.trans h.J) three_ne_zero
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureConeNs24.log_eventually_lem_26 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.matrix_linear_le_lem_14]
end ConvexMeasureConeNs24
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.log_le_lem_1560 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ k ≤ m,
    400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n h,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1032 n C₀ hm),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := by
    have := Real.log_le_self (x := s.ArtinGaloisStruct12 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.CoreArithmeticNs2686 at this
    linarith
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) :=
    calc ((s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ * s.ArtinGaloisStruct12 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.ArtinGaloisStruct12 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.ArtinGaloisStruct12 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.CoreArithmeticNs2686 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.CoreArithmeticNs2686
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by ring
    _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by rw [sq]; gcongr
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_198 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 1 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n h,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.CoreArithmeticNs2686, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end PlacedTensorLiouville.MatrixLinearNs370.Chain2
