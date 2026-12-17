module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exp_eq_of_number_field_lem {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    max 1 (w.valuation L x) = WithZero.exp (-min 0 (aux_sym_7900 w x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  · have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    conv_lhs => rw [← WithZero.exp_log h0, ← WithZero.exp_zero]
    rw [aux_sym_7900]
    rcases le_total 0 (WithZero.log (w.valuation L x)) with h | h
    · rw [max_eq_right (WithZero.exp_le_exp.2 h), min_eq_right (neg_nonpos.2 h), neg_neg]
    · rw [max_eq_left (WithZero.exp_le_exp.2 h), min_eq_left (neg_nonneg.2 h), neg_zero]

private lemma aux_le_lem_4310 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

theorem mvpoly_eval_le_of_number_field_lem {R L : Type} [CommRing R] [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (j₁ j₂ : L) :
    (a : ℝ) * (min 0 (aux_sym_7900 w j₁ : ℝ) + min 0 (aux_sym_7900 w j₂ : ℝ)) ≤
      aux_sym_7900 w (MvPolynomial.eval₂ θ ![j₁, j₂] P) := by
  classical
  set B : ℤ := a * (min 0 (aux_sym_7900 w j₁) + min 0 (aux_sym_7900 w j₂)) with h_step_18648
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have aux_sym_5406 : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (aux_sym_7900 w x)) ^ a := fun x n hn => by
    rw [← exp_eq_of_number_field_lem]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have key : w.valuation L (MvPolynomial.eval₂ θ ![j₁, j₂] P) ≤ WithZero.exp (-B) := by
    rw [MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_le _ fun d hd => ?_
    rw [map_mul, Fin.prod_univ_two, map_mul, map_pow, map_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ ≤ 1 * (WithZero.exp (-min 0 (aux_sym_7900 w j₁)) ^ a *
            WithZero.exp (-min 0 (aux_sym_7900 w j₂)) ^ a) :=
          mul_le_mul' (aux_le_lem_4310 w (hθ _))
            (mul_le_mul' (aux_sym_5406 _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀))
              (aux_sym_5406 _ _ ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
      _ = WithZero.exp (-B) := by
          rw [one_mul, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, h_step_18648]
          congr 1
          simp only [nsmul_eq_mul]
          ring
  have h_step_26621 : B ≤ aux_sym_7900 w (MvPolynomial.eval₂ θ ![j₁, j₂] P) := by
    by_cases h0 : w.valuation L (MvPolynomial.eval₂ θ ![j₁, j₂] P) = 0
    · simpa [aux_sym_7900, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [aux_sym_7900]
      omega
  have hcast : (a : ℝ) * (min 0 (aux_sym_7900 w j₁ : ℝ) + min 0 (aux_sym_7900 w j₂ : ℝ)) = (B : ℝ) := by
    rw [h_step_18648]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast h_step_26621

end AuxNs3019
