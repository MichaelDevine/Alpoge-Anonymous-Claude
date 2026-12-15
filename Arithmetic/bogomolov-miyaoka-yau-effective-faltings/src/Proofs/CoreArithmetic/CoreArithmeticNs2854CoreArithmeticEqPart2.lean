import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open scoped NNReal BigOperators
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_eq_of_prime_lem_22 {g : Nat.Primes → ℝ} {X : ℝ} (h : IsPadicValLogPrimeLePred g X) {k : ℝ}
    (hk : 0 ≤ k) : IsPadicValLogPrimeLePred (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem core_arithmetic_prop_of_prime_lem_48 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : IsPadicValLogPrimeLePred g X) (hX : X ≤ X') :
    IsPadicValLogPrimeLePred g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem polynomial_rings_eq_lem_4544 : IsCoreArithmeticEqPred906 := by
  intro mk A n S y y' hy hy'
  obtain ⟨polynomial_rings_eq_lem_7266, ly, CoreArithmeticNs834⟩ := hy
  obtain ⟨h_eq_hyp_1952, h_step_hyp_52312, h_eq_hyp_4446⟩ := hy'
  have hc := S.witt_subspace_eq_of_mvpoly_poly_lem_350.nonneg
  have hR : (1 : ℝ) ≤ S.CombinatoricsGraphNs470 := by exact_mod_cast S.one_le
  have hη := S.val_fld_6058
  obtain ⟨hcol, hdist, hip⟩ := S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.box y y' S.CombinatoricsGraphNs470 S.one_le polynomial_rings_eq_lem_7266 h_eq_hyp_1952 ly h_step_hyp_52312
  have CoreArithmeticNs646 := A.convex_measure_eq_zero_lem_348 polynomial_rings_eq_lem_7266
  have h_eq_hyp_8604 := A.convex_measure_eq_zero_lem_348 h_eq_hyp_1952
  have h_eq_hyp_7242 := A.convex_measure_eq_zero_lem_348 (polynomial_rings_eq_lem_7266.box h_eq_hyp_1952)
  have diff_on_diff_exists_lem_8 : Real.log (2 * S.CombinatoricsGraphNs470) ≤ 2 * S.CombinatoricsGraphNs470 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have ideal_iff_lem_88 : S.c₀ * S.CombinatoricsGraphNs470 * Real.log (2 * S.CombinatoricsGraphNs470) ≤ S.coreArithmeticDef_2634 := by
    calc S.c₀ * S.CombinatoricsGraphNs470 * Real.log (2 * S.CombinatoricsGraphNs470) ≤ S.c₀ * S.CombinatoricsGraphNs470 * (2 * S.CombinatoricsGraphNs470) := by gcongr
      _ = S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634]; ring
  have h_le_hyp_696 : 0 ≤ S.coreArithmeticDef_2634 := by rw [CoreArithmeticNs106.coreArithmeticDef_2634]; positivity
  have hX : IsPadicValLogPrimeLePred (fun ℓ => A.B.suppSumDef ℓ y y') (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) := core_arithmetic_prop_of_prime_lem_48 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h_dvd_hyp_98 : 0 < 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).prop_fld_698 hdist (core_arithmetic_eq_of_prime_lem_22 hX (k := 8 * S.CombinatoricsGraphNs470) (by positivity)) h_dvd_hyp_98
  have m₃ := (mk S).prop_fld_698 hip (core_arithmetic_eq_of_prime_lem_22 hX (k := 4 * S.CombinatoricsGraphNs470) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.CombinatoricsGraphNs470 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634)) / (8 * S.CombinatoricsGraphNs470 * S.η) =
        2 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.CombinatoricsGraphNs470 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634)) / (4 * S.CombinatoricsGraphNs470 * S.η) =
        2 * (2 * S.AbelianHeightsNs490 + S.coreArithmeticDef_2634) / S.η := by
      field_simp
    rw [e₈, e₄, CoreArithmeticNs106.coreArithmeticDef_1400, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have matrix_linear_mem_lem_1702 : S.mvpoly_poly_eq_lem_4 ^ 2 = 8 * (S.CombinatoricsGraphNs470 : ℝ) * S.η := Real.sq_sqrt h_dvd_hyp_98.le
    have h_le_hyp_9902 : 0 ≤ S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.primeDef_126 P y) (y := A.primeDef_126 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, ConvexMeasureReductionNs.convex_measure_eq_lem_3584] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.primeDef_126 P y) (A.primeDef_126 P y') ^ 2 + S.mvpoly_poly_eq_lem_4 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ h_le_hyp_9902]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
