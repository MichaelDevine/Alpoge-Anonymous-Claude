module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart31
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart18
public import Proofs.ConvexMeasure.ConvexMeasureNs1908BoxConvexMeasureNs2232Part2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs506
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : ConvexMeasureNs2232 s m q q')
include h
end Box
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_170 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 7 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s matrix_eq_zero_lem_168 p
  exact_mod_cast (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_884 (n C₀ : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J,
    ConvexMeasureSitesNs2 ((p.1 : ℕ) ^ n) s.lam (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.log_eventually_lem_28,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1010 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (n * (C₀ + 1)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2984 n C₀),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 80 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with
    s h_log_le_hyp_1168 ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ coreArithmeticDef_620 hn hl h80 matrix_eq_zero_lem_168 p
  have h_lt_hyp_1466 : 0 < s.J := by linarith
  have h_ne_zero_hyp_608 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have log_fld_4 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_log_le_hyp_1168 (by positivity)
  have artinGaloisDef_934 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by gcongr
      _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_ne_zero_hyp_608.le, by unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, artinGaloisDef_934⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := coreArithmeticDef_620 _ _ (by positivity) share (artinGaloisDef_934.trans (by linarith))
    rw [Sc.convexMeasureDef_126, pow_one, pow_one, ← le_div_iff₀' h_ne_zero_hyp_608] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_892 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    ConvexMeasureNs2232 s ((p.1 : ℕ) ^ n) (s.matrix_linear_le_lem_4 n C₀ k') (s.matrix_linear_le_lem_4 n C₀ k) := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.zmod_le_lem_88 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := C₀) (by omega),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 18 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with
    s submoduleDef_50 ⟨_, _, base⟩ matrix_eq_zero_lem_168 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.ArtinGaloisStruct12 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have core_arithmetic_le_lem_4752 : ∀ i, 1 ≤ i → s.ArtinGaloisStruct12 n C₀ ≤ s.matrix_linear_le_lem_4 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.convex_measure_le_lem_1610 _ _ _, s.convex_measure_le_lem_1610 _ _ _, fun X hX => (submoduleDef_50 _ X (core_arithmetic_le_lem_4752 k' (by omega)) hX).2 p,
    fun Y hY => (submoduleDef_50 _ Y (core_arithmetic_le_lem_4752 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.matrix_linear_le_lem_4 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.matrix_linear_le_lem_4, Sc.matrix_linear_le_lem_4]
    push_cast
    have pow : (1 : ℝ) ≤ s.ArtinGaloisStruct12 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k * s.ArtinGaloisStruct12 n C₀ := by gcongr
      _ ≤ (s.ArtinGaloisStruct12 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
