module
public import Proofs.NumberField.NumberFieldMatrixDet50

public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open IsDedekindDomain NumberField

private theorem sum_le_of_finset_lem_107 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 ≤ c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) ≤ c) :
    v (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux_sym_6589 _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem sum_lt_of_finset_lem_3 {K ι : Type*} [Field K] {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v)
    {c : ℝ} (hc : 0 < c) (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, v (g i) < c) :
    v (∑ i ∈ s, g i) < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (aux_sym_6589 _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem aux_eq_lem_11106 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {N : ℕ}
    (hN : N ≠ 0) {η : K} (hη : η ^ N = 1) : v η = 1 := by
  have h : v η ^ N = 1 := by rw [← map_pow, hη, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg η) hN).1 h

private theorem aux_eq_lem_4891 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {N : ℕ} (hN : v N = 1) {η : K} (hη : η ^ N = 1) (h_step_21851 : η ≠ 1) :
    v (1 - η) = 1 := by
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have aux_sym_5406 : ∀ i : ℕ, v (η ^ i) = 1 := fun i => by
    rw [map_pow, aux_eq_lem_11106 v aux_sym_6804 hη, one_pow]
  have hle : v (1 - η) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (aux_sym_6589 _ _).trans (max_le (by simp) ?_)
    rw [AbsoluteValue.map_neg, ← pow_one η, aux_sym_5406]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h_step_12338 : ∀ i ∈ Finset.range N, v (1 - η ^ i) < 1 := fun i _ => by
    rw [← mul_neg_geom_sum, map_mul]
    have hs : v (∑ k ∈ Finset.range i, η ^ k) ≤ 1 :=
      sum_le_of_finset_lem_107 aux_sym_6589 zero_le_one _ _ fun k _ => (aux_sym_5406 k).le
    exact (mul_le_of_le_one_right (v.nonneg _) hs).trans_lt hlt
  have hsum : (N : K) = ∑ i ∈ Finset.range N, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq h_step_21851, hη, sub_self, zero_div, sub_zero]
    simp
  have := sum_lt_of_finset_lem_3 aux_sym_6589 zero_lt_one _ _ h_step_12338
  rw [← hsum, hN] at this
  exact lt_irrefl _ this

private theorem finset_card_le_lem_16 {K : Type*} [Field K] {v : AbsoluteValue K ℝ}
    (aux_sym_6589 : IsNonarchimedean v) {N M : ℕ} (hN : v N = 1) (hMN : M < N) {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) :
    ∃ S : Finset K, M < S.card ∧ ∀ a ∈ S, v a ≤ 1 ∧ ∀ b ∈ S, a ≠ b → v (a - b) = 1 := by
  classical
  have aux_sym_6804 : N ≠ 0 := by omega
  have aux_sym_5102 : ∀ a ∈ (Finset.range N).image (ζ ^ ·), a ^ N = 1 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨(Finset.range N).image (ζ ^ ·), ?_, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    · exact hMN
    · intro i hi k hk hik
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hik
  · exact (aux_eq_lem_11106 v aux_sym_6804 (aux_sym_5102 a ha)).le
  · have aux_sym_4153 : v a = 1 := aux_eq_lem_11106 v aux_sym_6804 (aux_sym_5102 a ha)
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at aux_sym_4153
    have hdiff : a - b = a * (1 - b / a) := by field_simp
    have hη : (b / a) ^ N = 1 := by rw [div_pow, aux_sym_5102 a ha, aux_sym_5102 b hb, div_one]
    have h_step_21851 : b / a ≠ 1 := fun h => hab ((div_eq_one_iff_eq ha0).1 h).symm
    rw [hdiff, map_mul, aux_sym_4153, aux_eq_lem_4891 aux_sym_6589 hN hη h_step_21851, one_mul]

theorem aux_lem_10139 : AuxNs6421 := by
  intro F _ _ φ j w p M _ hp hj
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set h_step_50171 : ℂ := (ZMod.stdAddChar (1 : ZMod p) : ℂ) with h_step_8851
  set N : ℕ := p ^ (M + 1) with h_step_11421
  have aux_sym_6804 : N ≠ 0 := pow_ne_zero _ hp0
  have h_step_20572 : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N aux_sym_6804
  set h_step_41365 : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have h_step_35904 : h_step_50171 ^ p = 1 := by
    rw [h_step_8851, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  let K₀ : IntermediateField ℚ ℂ := φ.toRatAlgHom.fieldRange
  let E : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ {h_step_50171, h_step_41365}
  have : FiniteDimensional ℚ K₀ :=
    (AlgEquiv.ofInjectiveField φ.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({h_step_50171, h_step_41365} : Set ℂ)) := by
    refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rcases hx with rfl | rfl
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero hp0) (by rw [h_step_35904]; exact isIntegral_one)
    · exact IsIntegral.of_pow (Nat.pos_of_ne_zero aux_sym_6804) (by rw [h_step_20572.pow_eq_one]; exact isIntegral_one)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := { }
  have h_step_41144 : ∀ x, φ x ∈ E := fun x =>
    (le_sup_left : K₀ ≤ E) ⟨x, rfl⟩
  have hadj : ∀ z ∈ ({h_step_50171, h_step_41365} : Set ℂ), z ∈ E := fun z hz =>
    (le_sup_right : IntermediateField.adjoin ℚ {h_step_50171, h_step_41365} ≤ E) (IntermediateField.subset_adjoin ℚ _ hz)
  let _ : Algebra F E := (φ.codRestrict E h_step_41144).toAlgebra
  have halg : ∀ x, ((algebraMap F E x : E) : ℂ) = φ x := fun x => rfl
  obtain ⟨P, h_step_2512, h_step_53792⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have h_step_22978 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h_step_2512 (RingOfIntegers.not_isField E)
  let W : HeightOneSpectrum (𝓞 E) := ⟨P, h_step_2512.isPrime, h_step_22978⟩
  have : W.asIdeal.LiesOver w.asIdeal := h_step_53792
  have he : w.asIdeal.ramificationIdx' W.asIdeal ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver W.asIdeal w.ne_bot
  have hb : (1 : NNReal) < 2 := by norm_num
  let v : AbsoluteValue E ℝ := W.adicAbv hb
  have aux_sym_6589 : ∀ x : F, v (algebraMap F E x) =
      (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (w.valuation F x ^ w.asIdeal.ramificationIdx' W.asIdeal) : ℝ) := by
    intro x
    rw [HeightOneSpectrum.valuation_liesOver E w W x]
    rfl
  have h_step_29438 : IsNonarchimedean v := HeightOneSpectrum.isNonarchimedean_adicAbv W hb
  have hvp : v (p : E) = 1 := by
    rw [← map_natCast (algebraMap F E) p, aux_sym_6589, hp, one_pow, map_one, NNReal.coe_one]
  have h_step_20349 : 1 < v (algebraMap F E j) := by
    rw [aux_sym_6589]
    have h1 := WithZeroMulInt.toNNReal_strictMono hb (one_lt_pow₀ hj he)
    rw [map_one] at h1
    exact_mod_cast h1
  have h_step_54789 : v (N : E) = 1 := by rw [h_step_11421, Nat.cast_pow, map_pow, hvp, one_pow]
  have h_step_32120 : IsPrimitiveRoot (⟨h_step_41365, hadj h_step_41365 (by simp)⟩ : E) N :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) h_step_20572 Subtype.val_injective
  have hMN : M < N := (Nat.lt_succ_self M).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  obtain ⟨S, hS⟩ := finset_card_le_lem_16 h_step_29438 h_step_54789 hMN h_step_32120
  refine ⟨E.toSubfield, v, h_step_29438, h_step_41144, hadj h_step_50171 (by simp), ?_, ?_, S, hS⟩
  · intro a ha
    have h : a = algebraMap F E j := Subtype.ext (ha.trans (halg j).symm)
    rw [h]
    exact h_step_20349
  · intro a ha
    have h : a = (p : E) := Subtype.ext (by rw [ha]; simp)
    rw [h]
    exact hvp

end aux_sym_5167.AuxNs105.aux_sym_66
