module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixSumZmod

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open IsDedekindDomain NumberField

private theorem card_sum_le_lem_156 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem sum_lt_lem_46 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (core_arithmetic_eq_lem_15176 _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem abelian_heights_eq_lem_2144 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem artin_galois_eq_lem_2964 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (h_le_hyp_6070 : η ≠ 1) :
    v (1 - η) = 1 := by
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, abelian_heights_eq_lem_2144 v val_fld_4070 hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, deriv_coeff_nat_deg_le_lem_6]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h_abs_hyp_36 : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      card_sum_le_lem_156 core_arithmetic_eq_lem_15176 zero_le_one _ _ fun k _ => (deriv_coeff_nat_deg_le_lem_6 k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq h_le_hyp_6070, hη, sub_self, zero_div, sub_zero]
    simp
  have := sum_lt_lem_46 core_arithmetic_eq_lem_15176 zero_lt_one _ _ h_abs_hyp_36
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem card_ne_lem_6 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have val_fld_4070 : N ≠ 0 := by omega
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (abelian_heights_eq_lem_2144 v val_fld_4070 (witt_subspace_prop_of_mvpoly_poly_lem_138 a ha)).le
  · have polynomial_rings_lt_lem_106 : v a = 1 := abelian_heights_eq_lem_2144 v val_fld_4070 (witt_subspace_prop_of_mvpoly_poly_lem_138 a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at polynomial_rings_lt_lem_106
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, witt_subspace_prop_of_mvpoly_poly_lem_138 a ha, witt_subspace_prop_of_mvpoly_poly_lem_138 b hb, div_one]
    have h_le_hyp_6070 : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, polynomial_rings_lt_lem_106, artin_galois_eq_lem_2964 core_arithmetic_eq_lem_15176 hN hη h_le_hyp_6070, one_mul]

theorem artin_galois_ne_zero_lem_250 : SchemesCurvesPointsNs4 := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set h_step_hyp_56660 : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with h_step_hyp_10062
  set N : ℕ := p ^ (M + 1) with h_step_hyp_12946
  have val_fld_4070 : N ≠ 0 := pow_ne_zero _ hp0
  have h_step_hyp_23252 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N val_fld_4070
  set h_step_hyp_46822 : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have h_step_hyp_40630 : h_step_hyp_56660 ^ p = 1 := by
    rw [h_step_hyp_10062, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {h_step_hyp_56660, h_step_hyp_46822}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({h_step_hyp_56660, h_step_hyp_46822} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [h_step_hyp_40630]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero val_fld_4070) (by rw [h_step_hyp_23252.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have h_step_hyp_46572 : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({h_step_hyp_56660, h_step_hyp_46822} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {h_step_hyp_56660, h_step_hyp_46822} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E h_step_hyp_46572).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, h_step_hyp_2918, h_step_hyp_60788⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have h_ne_hyp_196 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h_step_hyp_2918 (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, h_step_hyp_2918.isPrime, h_ne_hyp_196⟩
  have : W.asIdeal.LiesOver w.asIdeal := h_step_hyp_60788
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have core_arithmetic_eq_lem_15176 : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have h_step_hyp_33434 : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, core_arithmetic_eq_lem_15176, hp, one_pow, map_one, NNReal.coe_one]
  have h_eq_zero_hyp_56 : 1 < v (algebraMap F E j) := by
    rw [core_arithmetic_eq_lem_15176]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have h_card_hyp_180 : v (N : E) = 1 := by rw [h_step_hyp_12946, Nat.cast_pow, map_pow, hvp, one_pow]
  have h_step_hyp_36400 : IsPrimitiveRoot (⟨h_step_hyp_46822, hadj h_step_hyp_46822 (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) h_step_hyp_23252 Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := card_ne_lem_6 h_step_hyp_33434 h_card_hyp_180 hMN h_step_hyp_36400
  refine ⟨E.toSubfield, v, h_step_hyp_33434, h_step_hyp_46572, hadj h_step_hyp_56660 (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact h_eq_zero_hyp_56
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end Arithmetic2.Variants.MatrixLinearNs12
