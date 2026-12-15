module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem convex_measure_le_of_sum_lem_16 {k : ℕ} (D : Data2 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a + 2 * R * nat_deg_exists_lem P (D.matrixLinearDef_38.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248
  · rw [Set.indicator_of_mem ha]
    have h := zmod_le_of_sum_lem_2 P (D.matrixLinearDef_38.deg a) u hq (2 * R)
    push_cast at h
    have hr := core_arithmetic_le_lem_2912 (D.matrixLinearDef_38.step a)
    have norm_le_lem_540 : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have h_step_hyp_30152 := val_eq_zero_lem_16 P (D.matrixLinearDef_38.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.PolynomialRingsNs1248 : ℝ)) with h1 | h1
      · rw [core_arithmetic_le_lem_3454 D h1]
        exact Finset.sum_eq_zero fun i _ => convex_measure_eq_zero_lem_770 P _ _
      · have h2 : (D.PolynomialRingsNs1248 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [core_arithmetic_lt_lem_900 D h2]
        exact Finset.sum_eq_zero fun i _ => convex_measure_eq_zero_lem_34 P _ _
    rw [hsum]
    positivity

theorem integral_le_lem_70 {k : ℕ} (D : Data2 A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q) / q := by
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => integrable_eq_lem_138 P D.matrixLinearDef_38 _ _
  have h_lin_indep_hyp_28 : Integrable ((Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a :=
    h_lin_indep_hyp_28.const_mul _
  have h_step_hyp_30152 : Integrable fun a : ℝ => 2 * (R : ℝ) * nat_deg_exists_lem P (D.matrixLinearDef_38.step a) (u : ZMod P) q :=
    (integrable_eq_of_zmod_lem P D.matrixLinearDef_38 _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.PolynomialRingsNs1248 : ℝ)) D.PolynomialRingsNs1248).indicator 1 a +
            2 * R * nat_deg_exists_lem P (D.matrixLinearDef_38.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add h_step_hyp_30152)
            fun a => convex_measure_le_of_sum_lem_16 P D u hq R a
      _ = 4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q := by
          rw [integral_add hind h_step_hyp_30152, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.PolynomialRingsNs1248 := Nat.cast_nonneg _; linarith), CoreArithmeticNs28]
          ring
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (f := fun i : Fin q =>
      ∫ a, IsConvexMeasureLePred90 P (D.matrixLinearDef_38.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.PolynomialRingsNs1248 + 2 * R * CoreArithmeticNs28 P D.matrixLinearDef_38 (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ polynomial_rings_eq_lem_1442.ne']
      exact hsum)
  exact ⟨i, hi⟩

end AnalyticZeroFree
