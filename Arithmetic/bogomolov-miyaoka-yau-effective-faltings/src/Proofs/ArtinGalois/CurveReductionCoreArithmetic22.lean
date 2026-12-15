module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def coreArithmeticDef_22 (j : ℕ) : ℂ := ((Int.fract (liouvilleNumber 2) / (j + 1) : ℝ) : ℂ)

private theorem artin_galois_eq_lem_5086 : Transcendental ℚ (Int.fract (liouvilleNumber 2)) := by
  have h : Transcendental ℚ (liouvilleNumber 2) := fun ha =>
    transcendental_liouvilleNumber le_rfl ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr ha)
  intro ha
  apply h
  simpa using ha.add (isAlgebraic_intCast (R := ℚ) ⌊liouvilleNumber 2⌋)

theorem artin_galois_eq_lem_1296 (j : ℕ) : Transcendental ℚ (coreArithmeticDef_22 j) := by
  have e : coreArithmeticDef_22 j = algebraMap ℝ ℂ (Int.fract (liouvilleNumber 2) / (j + 1)) := rfl
  rw [e, transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective]
  intro ha
  apply artin_galois_eq_lem_5086
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  have := ha.mul (isAlgebraic_algebraMap (R := ℚ) (A := ℝ) ((j : ℚ) + 1))
  rwa [map_add, map_one, map_natCast, div_mul_cancel₀ _ hj] at this

theorem inj_eq_lem_146 : Function.Injective coreArithmeticDef_22 := by
  intro a b h
  have h0 : Int.fract (liouvilleNumber 2) ≠ 0 := artin_galois_eq_lem_5086.ne_zero
  simp only [coreArithmeticDef_22, Complex.ofReal_inj] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have h' := mul_left_cancel₀ h0 h
  have hab : (a : ℝ) = b := by linarith
  exact_mod_cast hab

theorem norm_le_lem_874 (j : ℕ) : ‖coreArithmeticDef_22 j‖ ≤ 1 := by
  have h0 := Int.fract_nonneg (liouvilleNumber 2)
  have h1 := Int.fract_lt_one (liouvilleNumber 2)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [coreArithmeticDef_22, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

def IsCoeffNormSumLePred (D : ℕ) : ℝ :=
  1 + ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
    ‖(Lagrange.basis (Finset.range (D + 1)) coreArithmeticDef_22 j).coeff i‖

theorem coeff_nat_deg_norm_le_lem_2 (D : ℕ) : 1 ≤ IsCoeffNormSumLePred D :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem coeff_norm_le_of_nat_deg_lem_4 {D : ℕ} {Q : ℂ[X]} {M : ℝ} (hQ : Q.natDegree ≤ D)
    (h : ∀ j ≤ D, ‖Q.eval (coreArithmeticDef_22 j)‖ ≤ M) (i : ℕ) : ‖Q.coeff i‖ ≤ IsCoeffNormSumLePred D * M := by
  rw [IsCoeffNormSumLePred]
  set s := Finset.range (D + 1)
  set B : ℝ := ∑ j ∈ s, ∑ i ∈ s, ‖(Lagrange.basis s coreArithmeticDef_22 j).coeff i‖ with h_step_hyp_21066
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  rcases le_or_gt i D with hi | hi
  · have IsPolyCoeffNatDegLePred6 : Q.degree < s.card := by
      rw [Finset.card_range]
      exact (degree_le_of_natDegree_le hQ).trans_lt (by exact_mod_cast Nat.lt_succ_self D)
    rw [Lagrange.eq_interpolate inj_eq_lem_146.injOn IsPolyCoeffNatDegLePred6, Lagrange.interpolate_apply, finsetSum_coeff]
    simp only [coeff_C_mul]
    calc ‖∑ j ∈ s, Q.eval (coreArithmeticDef_22 j) * (Lagrange.basis s coreArithmeticDef_22 j).coeff i‖
        ≤ ∑ j ∈ s, M * ‖(Lagrange.basis s coreArithmeticDef_22 j).coeff i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (norm_nonneg _)
      _ ≤ M * B := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hM
          exact Finset.single_le_sum (f := fun i => ‖(Lagrange.basis s coreArithmeticDef_22 j).coeff i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      _ ≤ (1 + B) * M := by nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hi), norm_zero]
    exact mul_nonneg (by linarith) hM

theorem norm_le_of_coeff_nat_deg_lem_4 {D : ℕ} {Q : ℂ[X]} {M : ℝ} (hQ : Q.natDegree ≤ D) (h : ∀ i, ‖Q.coeff i‖ ≤ M) (j : ℕ) :
    ‖Q.eval (coreArithmeticDef_22 j)‖ ≤ (D + 1) * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (D + 1), ‖Q.coeff i * coreArithmeticDef_22 j ^ i‖ ≤ ∑ _i ∈ Finset.range (D + 1), M := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (norm_le_lem_874 j))).trans (h i)
    _ = (D + 1) * M := by simp

end Arithmetic2.CurveReduction
