module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem artin_galois_prop_of_card_lem_62 (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 w.A k) (Q : ℕ) {M : ℝ}
    (h_step_hyp_5328 : w.d.logSumDef_4 2000 E ((Q : ℤ), 1) ≤ M)
    (h_step_hyp_61964 : ∀ v : Fin k, w.d.logSumDef_4 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.ConvexMeasureNs2124 (((k : ℝ) + 1) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 P E' →
        dist (w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 := by
  classical
  have h_eq_hyp_1778 : (0 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) with h_step_hyp_26958
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by rw [h_step_hyp_26958]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.logSumDef_4 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact h_step_hyp_5328
    | some v => exact h_step_hyp_61964 v
  have key : ∀ o : Option (Fin k), ω.ConvexMeasureNs2124 (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 P E' →
        dist (w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef (pt o))))
          ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((pt o).1 : PrimeZmodPrimeStruct P), ((pt o).2 : PrimeZmodPrimeStruct P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, h_step_hyp_51018, h_step_hyp_45708, hdist⟩ := w.witt_subspace_eq_of_mvpoly_poly_lem_350.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (h_step_hyp_45708 ω.S).trans (hM o)
    have hm := ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω err h_step_hyp_51018 h_ideal_norm_ideal_lt_hyp_12 hB
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hm (le_of_eq ?_) ?_
    · rw [h_step_hyp_26958]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.val_fld_550
      have h4 : (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' h_exp_le_hyp_114
      have h2 := hdist P E' h_exp_le_hyp_114
      have hlt : 4 * (E.PolynomialRingsNs1248 : ℝ) * err P < 1 := by
        have h1 : 4 * (E.PolynomialRingsNs1248 : ℝ) * err P ≤ 4 * (E.PolynomialRingsNs1248 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.PolynomialRingsNs1248 : ℝ) * K < 1 := by
          rw [h_step_hyp_26958]
          have hpos : (0 : ℝ) < 4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef (pt o))))
        (y := (E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((pt o).1 : PrimeZmodPrimeStruct P), ((pt o).2 : PrimeZmodPrimeStruct P)))
      nlinarith
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω core_arithmetic_eq_lem_7230 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' h_exp_le_hyp_114
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' h_exp_le_hyp_114
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' h_exp_le_hyp_114

end AnalyticZeroFree
