module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51
public import Proofs.MvPolynomial.MvpolyPolyLocalization6
public import Proofs.MvPolynomial.MvpolyPolyLocalizationEq6
public import Proofs.MvPolynomial.MvpolyPolyCoeffEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly132

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518

open MvPolynomial
open scoped Polynomial

theorem aux_lem_310 : AuxNs158 := by
  intro G p q hG hpq h_step_8999
  obtain ⟨c, p₁, q₁, A, B, hc, rfl, rfl, hB, hAB⟩ := AuxNs158.AuxNs2733.aux_lem_17547 hpq
  have hG₁ : aeval ![p₁, q₁] G = 0 := by
    apply AuxNs158.AuxNs2733.eq_zero_of_poly_lem_4 hc
    rw [← AuxNs158.AuxNs2733.aeval_eq_of_mvpoly_lem_4]
    exact h_step_8999
  have h_step_1365 : 0 < p₁.natDegree ∨ 0 < q₁.natDegree := by
    rcases hpq with h | h
    · left
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    · right
      rw [Polynomial.natDegree_comp] at h
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have h_step_16681 : ¬ G ∣ B := by
    rintro ⟨K, rfl⟩
    exact hB (by rw [map_mul, hG₁, zero_mul])
  have hU : ∀ (w : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w →
      G ∣ AuxNs158.AuxNs2733.aux_sym_5556 w A B - X j * B ^ w.natDegree := by
    intro w j hj
    apply AuxNs158.AuxNs2733.of_aeval_lem_19 hG h_step_1365 hG₁
    rw [map_sub, AuxNs158.AuxNs2733.eq_of_poly_lem_280 _ w A B Polynomial.X hAB, map_mul, map_pow,
      aeval_X, hj,
      Polynomial.aeval_X_left_apply]
    ring
  obtain ⟨w, hw, i, hi⟩ : ∃ w : ℚ[X], 0 < w.natDegree ∧ ∃ i : Fin 2, ![p₁, q₁] i = w := by
    rcases h_step_1365 with h | h
    exacts [⟨p₁, h, 0, rfl⟩, ⟨q₁, h, 1, rfl⟩]
  obtain ⟨a, ha, hden⟩ := AuxNs158.AuxNs2733.aux_lem_29426 w hw
  refine ⟨p₁.comp (Polynomial.C a⁻¹ * Polynomial.X), q₁.comp (Polynomial.C a⁻¹ * Polynomial.X),
    (AuxNs158.AuxNs2733.aux_eq_zero_lem_2169 hG h_step_16681).toFinset, ?_⟩
  intro z hz h_step_18620
  have h_step_37778 : val B z ≠ 0 := fun h => h_step_18620 ((Set.Finite.mem_toFinset _).2 ⟨hz, h⟩)
  have hf : ∀ F : aux_sym_3199, aeval ![(z.1 : ℚ), (z.2 : ℚ)] F = val F z := fun _ => rfl
  have key : ∀ (w' : ℚ[X]) (j : Fin 2), ![p₁, q₁] j = w' →
      w'.eval (val A z / val B z) = ![(z.1 : ℚ), (z.2 : ℚ)] j := by
    intro w' j hj
    obtain ⟨K, hK⟩ := hU w' j hj
    have h0 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) hK
    rw [map_mul, hf G, hz, zero_mul, map_sub,
      AuxNs158.AuxNs2733.eq_of_poly_lem_280 _ w' A B (val A z / val B z)
        (by rw [hf, hf, div_mul_cancel₀ _ h_step_37778]),
      map_mul, map_pow, aeval_X, hf B, Polynomial.coe_aeval_eq_eval] at h0
    have h1 : (Polynomial.eval (val A z / val B z) w' - ![(z.1 : ℚ), (z.2 : ℚ)] j) *
        val B z ^ w'.natDegree = 0 := by
      rw [← h0]
      ring
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact absurd (pow_eq_zero_iff'.1 h0).1 h_step_37778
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

end aux_sym_5167.AuxNs288.AuxNs4518
