module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Valuation.ValuationMvpolyPoly10
public import Proofs.NumberField.NumberFieldValuationPolyEqZero

@[expose] public section

namespace AuxNs3019.AuxNs273


open Polynomial aux_sym_4157 IsDedekindDomain NumberField

private lemma exp_eq_of_number_field_lem_2 {L : Type} [Field L] [NumberField L]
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

private lemma le_of_number_field_lem_118 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {y : L} (hy : IsIntegral ℤ y) : w.valuation L y ≤ 1 :=
  w.valuation_le_one (K := L) (⟨y, hy⟩ : 𝓞 L)

private lemma coeff_eval_eq_of_poly_lem_15 {K : Type*} [Field K] (c : K[X]) (x : K) (k : ℕ)
    (h : (X - C x) ^ k ∣ c) : (c /ₘ (X - C x) ^ k).eval x = (c.comp (X + C x)).coeff k := by
  have hm : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hc : c = (X - C x) ^ k * (c /ₘ (X - C x) ^ k) := by
    conv_lhs => rw [← modByMonic_add_div c ((X - C x) ^ k)]
    rw [(modByMonic_eq_zero_iff_dvd hm).2 h, zero_add]
  set q := c /ₘ (X - C x) ^ k
  rw [hc, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero, eval_comp]

private lemma mvpoly_exp_le_of_number_field_lem_2 {L : Type} {R : Type*} [Field L] [NumberField L] [CommRing R]
    (w : HeightOneSpectrum (𝓞 L)) (θ : R →+* L) (hθ : ∀ x, IsIntegral ℤ (θ x))
    (P : MvPolynomial (Fin 2) R) (a : ℕ) (h₀ : P.degreeOf 0 ≤ a) (h₁ : P.degreeOf 1 ≤ a)
    (x₀ x₁ : L) (k : ℕ) :
    w.valuation L (((MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁)).coeff k) ≤
      WithZero.exp (-min 0 (aux_sym_7900 w x₀)) ^ a * WithZero.exp (-min 0 (aux_sym_7900 w x₁)) ^ a := by
  have aux_sym_5406 : ∀ (x : L) (n : ℕ), n ≤ a →
      w.valuation L x ^ n ≤ WithZero.exp (-min 0 (aux_sym_7900 w x)) ^ a := fun x n hn => by
    rw [← exp_eq_of_number_field_lem_2]
    exact (pow_le_pow_left' (le_max_right _ _) n).trans (pow_le_pow_right' (le_max_left _ _) hn)
  have aux_sym_4200 : (MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] P).comp (X + C x₁) =
      ∑ d ∈ P.support, C (θ (P.coeff d) * x₀ ^ d 0) * (X + C x₁) ^ d 1 := by
    rw [MvPolynomial.eval₂_eq', ← coe_compRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
  rw [aux_sym_4200, finsetSum_coeff]
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [coeff_C_mul, coeff_X_add_C_pow, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * WithZero.exp (-min 0 (aux_sym_7900 w x₀)) ^ a *
        (WithZero.exp (-min 0 (aux_sym_7900 w x₁)) ^ a * 1) :=
        mul_le_mul' (mul_le_mul' (le_of_number_field_lem_118 w (hθ _))
          (aux_sym_5406 _ _ ((MvPolynomial.monomial_le_degreeOf 0 hd).trans h₀)))
          (mul_le_mul' (aux_sym_5406 _ _ ((Nat.sub_le _ _).trans
            ((MvPolynomial.monomial_le_degreeOf 1 hd).trans h₁)))
            (le_of_number_field_lem_118 w (isIntegral_natCast _)))
    _ = _ := by rw [one_mul, mul_one]

private lemma le_of_number_field_exp_lem_2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (x₀ x₁ z : L) (a : ℕ)
    (h : w.valuation L z ≤
      WithZero.exp (-min 0 (aux_sym_7900 w x₀)) ^ a * WithZero.exp (-min 0 (aux_sym_7900 w x₁)) ^ a) :
    (a : ℝ) * (min 0 (aux_sym_7900 w x₀ : ℝ) + min 0 (aux_sym_7900 w x₁ : ℝ)) ≤ aux_sym_7900 w z := by
  set B : ℤ := a * (min 0 (aux_sym_7900 w x₀) + min 0 (aux_sym_7900 w x₁)) with h_step_18648
  have hB : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
  have key : w.valuation L z ≤ WithZero.exp (-B) := by
    refine h.trans (le_of_eq ?_)
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add, h_step_18648]
    congr 1
    simp only [nsmul_eq_mul]
    ring
  have h_step_26621 : B ≤ aux_sym_7900 w z := by
    by_cases h0 : w.valuation L z = 0
    · simpa [aux_sym_7900, h0] using hB
    · have := (WithZero.log_le_iff_le_exp h0).2 key
      rw [aux_sym_7900]
      omega
  have hcast : (a : ℝ) * (min 0 (aux_sym_7900 w x₀ : ℝ) + min 0 (aux_sym_7900 w x₁ : ℝ)) = (B : ℝ) := by
    rw [h_step_18648]
    push_cast
    rfl
  rw [hcast]
  exact_mod_cast h_step_26621

theorem le_of_number_field_mvpoly_lem_5 {M : Type} [Field M] [NumberField M]
    (w : HeightOneSpectrum (𝓞 M)) {R' : Type*} [CommRing R'] (θ : R' →+* M)
    (hθ : ∀ x, IsIntegral ℤ (θ x)) (Q : Polynomial (MvPolynomial (Fin 2) R')) (hQ : Q.Monic)
    (A p : ℕ) (aux_sym_8921 : ∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
      (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p)
    (x₀ x₁ : M) (e : ℕ) (aux_sym_2075 : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyRingHomDef_7 θ Q x₀).coeff i)
    (y : M) (hy : (polyFinsetCoeffDef_4 (mvpolyPolyRingHomDef_7 θ Q x₀) x₁ e).IsRoot y) :
    auxDef_9287 p A w x₀ x₁ ≤ aux_sym_7900 w y := by
  classical
  set S := mvpolyPolyRingHomDef_7 θ Q x₀ with hS
  have h_step_50624 : S.Monic := hQ.map _
  have h_step_51373 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have h_step_49601 : ∀ i, S.coeff i = MvPolynomial.eval₂ (C.comp θ) ![C x₀, X] (Q.coeff i) :=
    fun i => by rw [hS, mvpolyPolyRingHomDef_7, coeff_map]; rfl
  set D := polyFinsetCoeffDef_4 S x₁ e with hD
  have h_step_42700 : ∀ i ≤ Q.natDegree,
      D.coeff i = ((S.coeff i) /ₘ (X - C x₁) ^ ((Q.natDegree - i) * e)).eval x₁ := by
    intro i hi
    rw [hD, polyFinsetCoeffDef_4, finsetSum_coeff, Finset.sum_eq_single i, coeff_C_mul_X_pow, h_step_51373]
    · simp
    · intro j _ hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    · intro hni
      exact absurd (Finset.mem_range.2 (by omega)) hni
  have h_step_25083 : D.natDegree = Q.natDegree := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hD, polyFinsetCoeffDef_4, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl
    · rw [h_step_42700 _ le_rfl, Nat.sub_self, zero_mul, pow_zero, divByMonic_one, ← h_step_51373,
        h_step_50624.coeff_natDegree, eval_one]
      exact one_ne_zero
  have h_step_48837 : D.Monic := by
    rw [Monic, leadingCoeff, h_step_25083, h_step_42700 _ le_rfl, Nat.sub_self, zero_mul, pow_zero,
      divByMonic_one, ← h_step_51373, h_step_50624.coeff_natDegree, eval_one]
  have hsum : min 0 (aux_sym_7900 w x₀ : ℝ) + min 0 (aux_sym_7900 w x₁ : ℝ) ≤ 0 :=
    add_nonpos (min_le_left _ _) (min_le_left _ _)
  have hB : auxDef_9287 p A w x₀ x₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum
  refine le_of_number_field_poly_lem_13 w D h_step_48837 _ hB ?_ y hy
  intro k hk
  rw [h_step_25083] at hk ⊢
  rw [h_step_42700 k hk.le, coeff_eval_eq_of_poly_lem_15 _ _ _ (aux_sym_2075 k), h_step_49601]
  have hle := le_of_number_field_exp_lem_2 w x₀ x₁ _ _
    (mvpoly_exp_le_of_number_field_lem_2 w θ hθ (Q.coeff k) _ (aux_sym_8921 k).1 (aux_sym_8921 k).2 x₀ x₁
      ((Q.natDegree - k) * e))
  have ha : (((Q.natDegree - k) * A / p : ℕ) : ℝ) ≤ ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) := by
    have := Nat.cast_div_le (α := ℝ) (m := (Q.natDegree - k) * A) (n := p)
    rw [mul_div_assoc']
    exact_mod_cast this
  calc ((Q.natDegree - k : ℕ) : ℝ) * auxDef_9287 p A w x₀ x₁
      = ((Q.natDegree - k : ℕ) : ℝ) * (A / p : ℝ) *
        (min 0 (aux_sym_7900 w x₀ : ℝ) + min 0 (aux_sym_7900 w x₁ : ℝ)) := by
        rw [auxDef_9287]
        ring
    _ ≤ (((Q.natDegree - k) * A / p : ℕ) : ℝ) *
        (min 0 (aux_sym_7900 w x₀ : ℝ) + min 0 (aux_sym_7900 w x₁ : ℝ)) :=
        mul_le_mul_of_nonpos_right ha hsum
    _ ≤ _ := hle

end AuxNs3019.AuxNs273
