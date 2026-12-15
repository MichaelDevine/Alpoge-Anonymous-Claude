module
public import Proofs.MatrixLinear.ArtinGaloisNs2776PolynomialRings1486

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2776
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem ArtinGaloisNs1074.nat_deg_le_of_finrank_card_lem
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (artin_galois_exists_of_submodule_matrix_lem : ArtinGaloisNs1074 k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + IsMatrixLinearExistsPred462 k t (ω l) ≤ D := by
  classical
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  have hω := artin_galois_exists_of_submodule_matrix_lem.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => IsMatrixLinearExistsPred462 k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, IsMatrixLinearExistsPred462 k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, h_step_hyp_22732⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have h_norm_hyp_30 : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [h_step_hyp_22732]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have h_step_hyp_44440 : D < M := lt_of_lt_of_le hcon (hM l h_norm_hyp_30)
  obtain ⟨l1, h_step_hyp_48702, h_step_hyp_50946⟩ := exists_mem_eq_sup T ⟨l, h_norm_hyp_30⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have h_mem_hyp_478 : l1 ∈ S := mem_filter.2 ⟨h_step_hyp_48702, (h_step_hyp_22732.trans h_step_hyp_50946).symm⟩
  obtain ⟨convexMeasureDef_642, h_step_hyp_27216, h_step_hyp_46814⟩ := S.exists_max_image d ⟨l1, h_mem_hyp_478⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine matrix_linear_prop_of_nat_deg_lem_4 matrix_linear_exists_lem_1318 (hω.integral l) ?_
    rw [hdl]
    by_cases h_mem_hyp_2646 : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l h_mem_hyp_2646
      have core_arithmetic_eq_of_has_deriv_lem_2 : r l = (c l).eraseLead := by
        simp only [r, h_mem_hyp_2646, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [core_arithmetic_eq_of_has_deriv_lem_2]
        omega
      · exact absurd (core_arithmetic_eq_of_has_deriv_lem_2.trans h0) hr0
    · have hrc : r l = c l := by simp [r, h_mem_hyp_2646]
      by_cases polynomial_rings_eq_lem_148 : c l = 0
      · exact absurd (hrc.trans polynomial_rings_eq_lem_148) hr0
      have h_mem_hyp_4216 : l ∈ T := mem_filter.2 ⟨mem_univ l, polynomial_rings_eq_lem_148⟩
      have coeff_ne_zero_of_val_lem : (c l).natDegree + d l ≠ M := fun he => h_mem_hyp_2646 (mem_filter.2 ⟨h_mem_hyp_4216, he⟩)
      have := hM l h_mem_hyp_4216
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h_mem_hyp_2646 : l ∈ S
    · simp only [r, h_mem_hyp_2646, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, h_mem_hyp_2646]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := matrix_linear_prop_lem_722 h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have IsSumExistsPred28 : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [IsSumExistsPred28]
    exact h1.sub h2
  have h_ne_zero_hyp_500 : lc convexMeasureDef_642 ≠ 0 := leadingCoeff_ne_zero.2 (hS convexMeasureDef_642 h_step_hyp_27216).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc convexMeasureDef_642) * X ^ (d convexMeasureDef_642 - d l) else 0
  let e : K := algebraMap k K 1 * ω convexMeasureDef_642 + ∑ l ∈ univ.erase convexMeasureDef_642, aeval t (q l) * ω l
  have h_step_hyp_25444 : MatrixLinearNs1742 k t (Function.update ω convexMeasureDef_642 e) := hω.matrix_linear_eq_of_mvpoly_poly_lem_10 convexMeasureDef_642 one_ne_zero q
  have h_le_hyp_11046 : d convexMeasureDef_642 ≤ M := by
    have := (hS convexMeasureDef_642 h_step_hyp_27216).2
    omega
  have hM1 : 1 ≤ M := by omega
  have h_step_hyp_61258 : algebraMap k K (lc convexMeasureDef_642) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 h_ne_zero_hyp_500
  have he : e * (algebraMap k K (lc convexMeasureDef_642) * t ^ (M - d convexMeasureDef_642)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ convexMeasureDef_642)]
    simp only [h_step_hyp_27216, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases h_mem_hyp_2646 : l ∈ S
      · have hle : d l ≤ d convexMeasureDef_642 := h_step_hyp_46814 l h_mem_hyp_2646
        simp only [q, h_mem_hyp_2646, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d convexMeasureDef_642 - d l) + (M - d convexMeasureDef_642) by omega, pow_add]
        field_simp
      · simp [q, h_mem_hyp_2646]
  have h_eq_hyp_322 : e * t * t⁻¹ ^ d convexMeasureDef_642 = algebraMap k K (lc convexMeasureDef_642)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d convexMeasureDef_642 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d convexMeasureDef_642 = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow]
    have deriv_coeff_nat_deg_le_lem_6 : t * t⁻¹ ^ d convexMeasureDef_642 = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d convexMeasureDef_642 = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d convexMeasureDef_642 := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d convexMeasureDef_642 * t⁻¹ ^ d convexMeasureDef_642) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, deriv_coeff_nat_deg_le_lem_6]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d convexMeasureDef_642) := by
    rw [h_eq_hyp_322]
    exact (polynomial_rings_prop_lem_1486 (Subalgebra.algebraMap_mem _ _)).mul hg
  have h_step_hyp_44916 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using h_step_hyp_25444.integral convexMeasureDef_642
  have he0 : e ≠ 0 := by
    simpa using (h_step_hyp_25444.nat_deg_eq_of_lin_indep_deriv_lem hcard).ne_zero convexMeasureDef_642
  rcases Nat.eq_zero_or_pos (d convexMeasureDef_642) with h0 | hpos
  · apply he0
    refine matrix_linear_eq_zero_lem_326 hK ht h_step_hyp_44916 ?_
    simpa [h0] using hint
  · have hle : IsMatrixLinearExistsPred462 k t e ≤ d convexMeasureDef_642 - 1 := by
      apply matrix_linear_le_lem_1498
      obtain ⟨j, hj⟩ : ∃ j, d convexMeasureDef_642 = j + 1 := ⟨d convexMeasureDef_642 - 1, by omega⟩
      have h_step_hyp_62094 : e * t * t⁻¹ ^ d convexMeasureDef_642 = e * t⁻¹ ^ (d convexMeasureDef_642 - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← h_step_hyp_62094]
      exact hint
    have hsum := artin_galois_exists_of_submodule_matrix_lem.2 _ h_step_hyp_25444
    simp only [hdl] at hsum
    have h_det_eq_hyp_6 : ∑ l, IsMatrixLinearExistsPred462 k t (Function.update ω convexMeasureDef_642 e l) + d convexMeasureDef_642 =
        ∑ l, d l + IsMatrixLinearExistsPred462 k t e := by
      rw [← add_sum_erase _ _ (mem_univ convexMeasureDef_642), ← add_sum_erase _ _ (mem_univ convexMeasureDef_642)]
      have h_prod_mem_hyp_4 : ∑ x ∈ univ.erase convexMeasureDef_642, IsMatrixLinearExistsPred462 k t (Function.update ω convexMeasureDef_642 e x) =
          ∑ x ∈ univ.erase convexMeasureDef_642, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [h_prod_mem_hyp_4, Function.update_self]
      omega
    omega

end Corollaries.Curves.ArtinGaloisNs2776
