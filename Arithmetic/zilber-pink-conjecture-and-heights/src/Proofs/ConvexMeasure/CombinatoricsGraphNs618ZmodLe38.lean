module

public import Proofs.WittSubspace.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart44
public import Proofs.MatrixLinear.CombinatoricsGraphNs618IntegralLe138

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem zmod_le_lem_38 {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (h_step_hyp_24928 : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.MatrixLinearNs2764 ((u : ℚ), 1)) (hu' : D.MatrixLinearNs2764 ((u' : ℚ), 1)) :
    dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
        ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := integral_le_lem_70 P D u hq (R₀ + 1)
  generalize h_step_hyp_2560 : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize h_step_hyp_26416 : (∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← h_step_hyp_26416]
    exact MeasureTheory.integral_nonneg fun a => convex_measure_le_lem_4030 P _ _ _
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.MatrixLinearNs2764 ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((t : ℚ), 1)).matrix_linear_eq_lem_3254))
        ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using h_ne_zero_hyp_604
    · rw [← h_step_hyp_26416]
      exact integral_le_lem_138 P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← h_step_hyp_2560]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 h_step_hyp_24928
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have h_eq_hyp_6180 := dist_triangle_right ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
    ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254))
    ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254))
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
    (y := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254))
  have ha0 := dist_nonneg (x := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
    (y := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254))
  have polynomial_rings_eq_lem_496 := dist_nonneg (x := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254))
    (y := (A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254))
  generalize dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
    ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254)) = d at h_eq_hyp_6180 core_arithmetic_exists_lem_828 ⊢
  generalize dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254))
    ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254)) = a at h_eq_hyp_6180 ha ha0
  generalize dist ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u' : ℚ), 1)).matrix_linear_eq_lem_3254))
    ((A.pl P).nu_2 ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)).matrix_linear_eq_lem_3254)) = b at h_eq_hyp_6180 hb polynomial_rings_eq_lem_496
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_eq_hyp_6180 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by exact_mod_cast sum_le_lem_672 D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * ((R₀ + 1 : ℕ) : ℝ) * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * ((R₀ + 1 : ℕ) : ℝ) * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q) / q) / k =
      8 * q * (D.PolynomialRingsNs1248 / k) + 4 * (R₀ + 1) * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.PolynomialRingsNs1248 : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ h_lt_hyp_660]; linarith
  have h4 : 8 * (q : ℝ) * (D.PolynomialRingsNs1248 / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end AnalyticZeroFree
