import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart26
import Proofs.ConvexMeasure.ConvexMeasureNs1908BoxConvexMeasureNs2232

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666 ConvexMeasureNs506
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_892 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (p : PolynomialRingsNs922 C₀ s.J) (k k' : ℕ), 1 ≤ k →
        k < k' →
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
    exact mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908
