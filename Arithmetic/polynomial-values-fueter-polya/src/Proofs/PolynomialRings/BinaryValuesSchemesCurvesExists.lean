module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial
public import Proofs.PolynomialRings.BinaryValuesPoly110
public import Proofs.PolynomialRings.BinaryValuesFieldSchemesCurvesEq
public import Proofs.PolynomialRings.BinaryValuesCoeffEq322
public import Proofs.ArtinGalois.BinaryValuesFieldMatrixLinear1236

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial
open scoped Polynomial

theorem schemes_curves_exists_lem : PolynomialRingsNs42 := by
  intro G p q hG hpq h_cont_hyp_50
  obtain ⟨c, p₁, q₁, A, B, hc, rfl, rfl, hB, hAB⟩ := PolynomialRingsNs42.PolynomialRingsNs892.tendsto_exists_of_mvpoly_poly_lem_2 hpq
  have hG₁ : aeval ![p₁, q₁] G = 0 := by
    apply PolynomialRingsNs42.PolynomialRingsNs892.poly_abs_eq_zero_of_nat_deg_lem hc
    rw [← PolynomialRingsNs42.PolynomialRingsNs892.schemes_curves_eq_of_mvpoly_poly_lem]
    exact h_cont_hyp_50
  have h_nat_deg_lt_hyp : 0 < p₁.natDegree ∨ 0 < q₁.natDegree := by
    rcases hpq with h | h
    · left
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    · right
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have h_step_hyp_18880 : ¬ G ∣ B := by
    rintro ⟨K, rfl⟩
    exact hB (by rw [map_mul, hG₁, zero_mul])
  have hU : ∀ (w : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w →
      G ∣ PolynomialRingsNs42.PolynomialRingsNs892.IsMvpolyPolySuppLePred16 w A B - X j * B ^ w.natDegree := by
    intro w j hj
    apply PolynomialRingsNs42.PolynomialRingsNs892.polynomial_rings_dvd_of_irred_nat_deg_lem hG h_nat_deg_lt_hyp hG₁
    rw [map_sub, PolynomialRingsNs42.PolynomialRingsNs892.artin_galois_eq_lem_9650 _ w A B Polynomial.X hAB, map_mul, map_pow,
      aeval_X, hj,
      Polynomial.aeval_X_left_apply]
    ring
  obtain ⟨w, hw, i, hi⟩ : ∃ w : ℚ[X], 0 < w.natDegree ∧ ∃ i : Fin 2, ![p₁, q₁] i = w := by
    rcases h_nat_deg_lt_hyp with h | h
    exacts [⟨p₁, h, 0, rfl⟩, ⟨q₁, h, 1, rfl⟩]
  obtain ⟨a, ha, hden⟩ := PolynomialRingsNs42.PolynomialRingsNs892.core_arithmetic_ne_zero_lem_692 w hw
  refine ⟨p₁.comp (Polynomial.C a⁻¹ * Polynomial.X), q₁.comp (Polynomial.C a⁻¹ * Polynomial.X),
    (PolynomialRingsNs42.PolynomialRingsNs892.abs_eq_zero_of_prime_lem_2 hG h_step_hyp_18880).toFinset, ?_⟩
  intro z hz h_abs_hyp_52
  have h_step_hyp_42790 : val B z ≠ 0 := fun h => h_abs_hyp_52 ((Set.Finite.mem_toFinset _).2 ⟨hz, h⟩)
  have hf : ∀ F : BinaryPolynomial, aeval ![(z.1 : ℚ), (z.2 : ℚ)] F = val F z := fun _ => rfl
  have key : ∀ (w' : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w' →
      w'.eval (val A z / val B z) = ![(z.1 : ℚ), (z.2 : ℚ)] j := by
    intro w' j hj
    obtain ⟨K, hK⟩ := hU w' j hj
    have h0 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) hK
    rw [map_mul, hf G, hz, zero_mul, map_sub,
      PolynomialRingsNs42.PolynomialRingsNs892.artin_galois_eq_lem_9650 _ w' A B (val A z / val B z)
        (by rw [hf, hf, div_mul_cancel₀ _ h_step_hyp_42790]),
      map_mul, map_pow, aeval_X, hf B, Polynomial.coe_aeval_eq_eval] at h0
    have h1 : (Polynomial.eval (val A z / val B z) w' - ![(z.1 : ℚ), (z.2 : ℚ)] j) *
        val B z ^ w'.natDegree = 0 := by
      rw [← h0]
      ring
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (pow_eq_zero_iff'.1 h0).1 h_step_hyp_42790
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (t : ℚ) = a * (val A z / val B z) := by
    refine hden _ (![z.1, z.2] i) ?_
    rw [key w i hi]
    fin_cases i <;> simp
  refine ⟨t, ?_⟩
  have hτ : a⁻¹ * (t : ℚ) = val A z / val B z := by
    rw [ht, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hτ]
  rw [key p₁ 0 rfl, key q₁ 1 rfl]
  simp

end Arithmetic2.Deduction.BinaryValues
