import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_3700 : IsArtinGaloisEqPred474 := by
  intro formHeight val_fld_6034 L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := formHeight L Ω K t x ht hx B hB
  have s1 : B D (convex_measure_eq_lem_120 K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (convex_measure_eq_lem_120 K t) = 1 := by rw [hB.symm]; exact hfH
  have witt_subspace_eq_lem_2272 : B D (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) = B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (core_arithmetic_eq_lem_154 K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, h_deriv_ne_zero_hyp_6, h_tot_deg_le_hyp_92⟩ := exists_rat_btwn hc1
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < de := h_deriv_ne_zero_hyp_6
  have core_arithmetic_eq_lem_3242 : (de : ℝ) ≤ 1 := (h_tot_deg_le_hyp_92.trans_le (min_le_left _ _)).le
  have has_deriv_eq_lem_62 : (de : ℝ) < B D D / (|B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (core_arithmetic_eq_lem_154 K ({1, x} : Finset K))| + 1) :=
    h_tot_deg_le_hyp_92.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) D with hb
  set c := B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) with hc
  have h_poly_hyp_102 : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at has_deriv_eq_lem_62
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, val_fld_5822, val_fld_6406⟩ := exists_rat_btwn hint
  have coreArithmeticDef_660 : ∀ E, B (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) E =
      B D E + de * B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) E - T * B (convex_measure_eq_lem_120 K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have h_step_hyp_30730 : ∀ E, B E (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) =
      B E D + de * B E (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) - T * B E (convex_measure_eq_lem_120 K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (convex_measure_eq_lem_120 K t) (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) = de := by
    rw [h_step_hyp_30730, hD, hfH, hff]; ring
  have h_le_hyp_12056 : B (core_arithmetic_eq_lem_154 K ({1, x} : Finset K)) (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) = b + de * c - T := by
    rw [h_step_hyp_30730, s2]; ring
  have h_eq_hyp_7050 : B (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) (D + de • core_arithmetic_eq_lem_154 K ({1, x} : Finset K) - T • convex_measure_eq_lem_120 K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [coreArithmeticDef_660, h_step_hyp_30730, h_step_hyp_30730, h_step_hyp_30730, hff, hfH, s1, s2, witt_subspace_eq_lem_2272, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := val_fld_6034 L Ω K t x ht hx B hB _ (by rw [h_eq_hyp_7050]; nlinarith) (by rw [hfP]; exact core_arithmetic_exists_lem_828)
  have := artin_galois_le_lem_2384 hB (artin_galois_eq_lem_5944 x) hE
  rw [h_le_hyp_12056] at this
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
