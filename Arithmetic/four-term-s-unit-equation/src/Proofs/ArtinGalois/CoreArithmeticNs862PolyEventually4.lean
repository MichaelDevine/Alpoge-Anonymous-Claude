import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section

namespace Arithmetic2.CoreArithmeticNs862

open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven
open Equiv

namespace ArtinGaloisNs1852

open Polynomial IntermediateField

theorem poly_eventually_lem_4 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {y : L}
    (hy : ∀ c : k, v (y - algebraMap k L c) = 1) (n : ℕ) : ∀ P : k[X], P ≠ 0 → P.natDegree = n → v (aeval y P) = 1 := by
  induction n with
  | zero =>
    intro P h0 h
    rw [eq_C_of_natDegree_eq_zero h] at h0 ⊢
    rw [aeval_C]; exact hk _ (C_ne_zero.1 h0)
  | succ n ih =>
    intro P h0 h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hc
    have q0 := right_ne_zero_of_mul h0
    rw [natDegree_mul (X_sub_C_ne_zero c) q0, natDegree_X_sub_C] at h
    rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, hy, ih Q q0 (by omega), one_mul]

theorem polynomial_rings_lt_lem_272 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => poly_eventually_lem_4 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ matrixLinearDef_936
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => matrixLinearDef_936 (Subtype.ext (by simp [e]))
  have core_arithmetic_eq_lem_23628 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := core_arithmetic_eq_lem_23628
  obtain ⟨Q, hQ, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h0 0
  have t0 : t ≠ 0 := fun z => ht (z ▸ isAlgebraic_zero)
  rw [C_0, sub_zero] at hQ hd
  rw [hQ, map_mul, map_pow, aeval_X] at e
  replace e := (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0)
  rw [← Q.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C] at e
  have h7 : v (aeval t Q.divX) ≤ 1 := by
    rw [aeval_eq_sum_range]
    refine v.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' h1.le i)
    rcases eq_or_ne (Q.divX.coeff i) 0 with z | z
    · simp [z]
    · exact (h5 _ z).le
  have h_dvd_hyp_98 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_dvd_hyp_98
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_dvd_hyp_98

theorem polynomial_rings_nonempty_lem_12 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : MatrixLinearNs232 k L) :
    (points_2 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => polynomial_rings_lt_lem_272 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem artin_galois_le_lem_3078 : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

theorem artin_galois_prop_lem_2604 {L : Type} [Field L] [Algebra ℂ L] (t x : L) (ht : ℂ⟮t⟯ = ⊤)
    (hx : Transcendental ℂ x) : Transcendental ℂ t := by
  intro h
  apply hx
  have : FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)

def artinGaloisDef_374 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0 : ℝ), a.toAdd + b.toAdd) = toLex ((0 : ℝ), a.toAdd) + toLex ((0 : ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem mono_eq_zero_lem_2 : Monotone artinGaloisDef_374 := by
  intro a b h
  show toLex ((0 : ℝ), a.toAdd) ≤ toLex ((0 : ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem artin_galois_eq_zero_lem_236 (γ : WithZero (Multiplicative ℤ)) :
    matrixLinearDef_900 (WithZero.map' artinGaloisDef_374 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [matrixLinearDef_900]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, matrixLinearDef_900, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl

theorem artin_galois_eq_lem_4634 (n : ℤ) :
    IsPolynomialRingsIffPred48 (WithZero.map' artinGaloisDef_374 (WithZero.exp n)) = -n := by
  show IsPolynomialRingsIffPred48 (WithZero.map' artinGaloisDef_374 ((Multiplicative.ofAdd n : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, IsPolynomialRingsIffPred48, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem artin_galois_eq_of_prime_spectrum_ideal_lem_2 (c : ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℂ[X]) (core_arithmetic_eq_lem_15176 : v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c : ℤ)) := by
  have key : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← core_arithmetic_eq_lem_15176,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]

theorem artin_galois_ne_zero_lem_314 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (c : ℂ) : ∃ v : Valuation L Γ, Place ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → IsPolynomialRingsIffPred48 (v (aeval t Q)) = Q.rootMultiplicity c := by
  have coeff_ne_zero_of_val_lem : ∀ Q : ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t : ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (coeff_ne_zero_of_val_lem Q (nonZeroDivisors.ne_zero hQ)))
  have he : ∀ Q : ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t : ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (coeff_ne_zero_of_val_lem Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj : Function.Surjective e := fun x => by
    have h1 : ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E : RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P : IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w : Valuation L Γ := ((P.valuation (RatFunc ℂ)).map (WithZero.map' artinGaloisDef_374)
    (WithZero.map'_mono mono_eq_zero_lem_2)).comap (E.symm : L →+* RatFunc ℂ)
  have hw : ∀ Q : ℂ[X], Q ≠ 0 → IsPolynomialRingsIffPred48 (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1 : E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show IsPolynomialRingsIffPred48 (WithZero.map' artinGaloisDef_374 (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, artin_galois_eq_of_prime_spectrum_ideal_lem_2 c Q hQ P rfl, artin_galois_eq_lem_4634,
      neg_neg]
  refine ⟨w, ⟨fun g => artin_galois_eq_zero_lem_236 _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [IsPolynomialRingsIffPred48]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]

theorem artin_galois_eq_lem_9222 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem artin_galois_eq_zero_lem_400 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  unfold IsPolynomialRingsIffPred48
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]

theorem nat_deg_ne_zero_lem_10 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) : ∃ v : Valuation L Γ, Place ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → IsPolynomialRingsIffPred48 (v (aeval t Q)) = -(Q.natDegree : ℤ) := by
  have t0 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs : ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have core_arithmetic_eq_lem_17954 : Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, core_arithmetic_eq_lem_15176, hQ⟩ := artin_galois_ne_zero_lem_314 t⁻¹ hs core_arithmetic_eq_lem_17954 0
  refine ⟨v, core_arithmetic_eq_lem_15176, fun Q h_ne_zero_hyp_604 => ?_⟩
  let _ : Invertible t := invertibleOfNonzero t0
  have e : aeval t Q = aeval t⁻¹ Q.reverse * t ^ Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have abelianHeightsDef_526 : Q.reverse ≠ 0 := fun z => h_ne_zero_hyp_604 (reverse_eq_zero.1 z)
  have h1 : IsPolynomialRingsIffPred48 (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ abelianHeightsDef_526, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact h_ne_zero_hyp_604 (leadingCoeff_eq_zero.1 h)
  have h2 : IsPolynomialRingsIffPred48 (v t⁻¹) = 1 := by
    have matrix_linear_eq_lem_2478 : rootMultiplicity (0 : ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, matrix_linear_eq_lem_2478, Nat.cast_one]
  have witt_subspace_prop_lem_328 : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have h_ne_zero_hyp_650 : v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3 : IsPolynomialRingsIffPred48 (v t) = -1 := by
    have := artin_galois_eq_lem_9222 witt_subspace_prop_lem_328 h_ne_zero_hyp_650
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have matrix_linear_le_lem_2040 := artin_galois_eq_zero_lem_400
    omega
  have h4 : ∀ n : ℕ, IsPolynomialRingsIffPred48 (v (t ^ n)) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [artin_galois_eq_zero_lem_400]
    | succ n ih =>
      rw [pow_succ, map_mul, artin_galois_eq_lem_9222 ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) witt_subspace_prop_lem_328, ih,
        h3]
      push_cast; ring
  have a0 : aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact h_ne_zero_hyp_604 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, artin_galois_eq_lem_9222 ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]

theorem irred_exists_lem_6 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) :
    ∃ (g : L) (P : Fin 4 → ℂ[X]), g ≠ 0 ∧ (∀ i, P i ≠ 0) ∧
      (∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) ∧ ∀ i, u i = g * aeval t (P i) := by
  have hmem : ∀ i, ∃ r s : ℂ[X], u i = aeval t r / aeval t s := fun i => by
    have h : u i ∈ ℂ⟮t⟯ := by rw [ht]; exact IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := ℂ) (u i)).1 h
  choose r s hrs using hmem
  have hs : ∀ i, aeval t (s i) ≠ 0 := fun i e => hu i (by rw [hrs i, e, div_zero])
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → ℂ[X], ∀ i, R i = r i * ∏ k ∈ Finset.univ.erase i, s k :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, h_step_hyp_19510⟩ : ∃ Q : ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ : aeval t Q ≠ 0 := by
    rw [h_step_hyp_19510, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have h_mem_hyp_98 : ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp : aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [h_step_hyp_19510, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have coeff_ne_zero_of_val_lem : ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ coeff_ne_zero_of_val_lem]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have h_step_hyp_14068 : R 0 ≠ 0 := fun e => hu 0 (by rw [h_mem_hyp_98 0, e, map_zero, zero_div])
  have hG : Finset.univ.gcd R ≠ 0 := fun e => h_step_hyp_14068 (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have h_le_hyp_1668 : aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q * aeval t (S i) := fun i => by
    rw [h_mem_hyp_98 i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero h_le_hyp_1668 hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))

theorem artin_galois_eq_lem_5732 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem artin_galois_le_lem_2106 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : matrixLinearDef_900 a = matrixLinearDef_900 b) (h : a ≤ b) :
    IsPolynomialRingsIffPred48 b ≤ IsPolynomialRingsIffPred48 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith

theorem artin_galois_exists_lem_208 {L : Type} [Field L] [Algebra ℂ L] (t : L) (u : Fin 4 → L) (g : L)
    (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (hP : ∀ i, aeval t (P i) ≠ 0)
    (h_step_hyp_13988 : ∀ i, u i = g * aeval t (P i)) (v : Valuation L Γ) (core_arithmetic_eq_lem_15176 : Place ℂ v) (m : Fin 4 → ℤ)
    (hm : ∀ i, IsPolynomialRingsIffPred48 (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, nat_deg_exists_lem v u i = m i - m k := by
  have coeff_ne_zero_of_val_lem : ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have polynomial_rings_eq_of_inj_prod_lem : v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu : ∀ i, IsPolynomialRingsIffPred48 (v (u i)) = IsPolynomialRingsIffPred48 (v g) + m i := fun i => by
    rw [h_step_hyp_13988, map_mul, artin_galois_eq_lem_5732 polynomial_rings_eq_of_inj_prod_lem (coeff_ne_zero_of_val_lem i), hm]
  have hu0 : ∀ i, v (u i) ≠ 0 := fun i => by rw [h_step_hyp_13988, map_mul]; exact mul_ne_zero polynomial_rings_eq_of_inj_prod_lem (coeff_ne_zero_of_val_lem i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA : norm_le_lem v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle : v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := artin_galois_le_lem_2106 (hu0 j) (hu0 k) (by rw [core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [nat_deg_exists_lem, hA, hu]; ring

theorem artin_galois_prop_of_irred_sum_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (tt : Transcendental ℂ t)
    (u : Fin 4 → L) (hsum : ∑ i, u i = 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (matrix_linear_mem_lem_1702 : ∃ i j, Transcendental ℂ (u i / u j)) (hat : IsWittSubspaceExistsPred316 ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g : L) (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (h0 : ∀ i, P i ≠ 0)
    (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (h_step_hyp_13988 : ∀ i, u i = g * aeval t (P i))
    (hA : ∀ c : ℂ, ∃ v : Valuation L Γ, Place ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → IsPolynomialRingsIffPred48 (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB : ∃ v : Valuation L Γ, Place ℂ v ∧ ∀ Q : ℂ[X], Q ≠ 0 → IsPolynomialRingsIffPred48 (v (aeval t Q)) = -(Q.natDegree : ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i + P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP : ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have : g * aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← h_step_hyp_13988]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [h_step_hyp_13988, h_step_hyp_13988, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := matrix_linear_mem_lem_1702
    have hc : ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g * algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [h_step_hyp_13988 k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_46874⟩ := hA c
    obtain ⟨k, hk, ho⟩ := artin_galois_exists_lem_208 t u g P hg hP h_step_hyp_13988 v core_arithmetic_eq_lem_15176
      (fun i => ((P i).rootMultiplicity c : ℤ)) (fun i => h_step_hyp_46874 _ (h0 i))
    obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := hcop _ (irreducible_X_sub_C c)
    have m0 : (P linear_recurrence_eq_lem_476).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => core_arithmetic_exists_lem_758 (dvd_iff_isRoot.2 r)
    have h_le_hyp_916 := hk linear_recurrence_eq_lem_476
    simp only [m0] at h_le_hyp_916
    have h1 : IsPolynomialRingsIffPred48 (v (aeval t (X - C c))) = 1 := by
      rw [h_step_hyp_46874 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v core_arithmetic_eq_lem_15176 ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_46874⟩ := hB
    obtain ⟨k, hk, ho⟩ := artin_galois_exists_lem_208 t u g P hg hP h_step_hyp_13988 v core_arithmetic_eq_lem_15176
      (fun i => -((P i).natDegree : ℤ)) (fun i => h_step_hyp_46874 _ (h0 i))
    have hd : (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx : v t ≠ 0 := v.ne_zero_iff.2 matrix_linear_exists_lem_1318
    have htv : IsPolynomialRingsIffPred48 (v t) = -1 := by
      have := h_step_hyp_46874 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have matrix_linear_le_lem_2040 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]; rfl
    have core_arithmetic_eq_lem_1284 : IsPolynomialRingsIffPred48 (v t⁻¹) = 1 := by
      have e := artin_galois_eq_lem_5732 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, matrix_linear_le_lem_2040, htv] at e
      rw [map_inv₀]; omega
    have := hat v core_arithmetic_eq_lem_15176 ⟨_, core_arithmetic_eq_lem_1284⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega

theorem artin_galois_not_of_irred_nat_deg_lem (hD : IsFinrankCoeffValExistsPred) (P : Fin 4 → ℂ[X]) (h0 : ∀ i, P i ≠ 0) (hs : ∑ i, P i = 0)
    (hoff : ∀ i j, i ≠ j → P i + P j ≠ 0) (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i)
    (hnc : ∃ i, 0 < (P i).natDegree)
    (hm : ∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c)
    (hd : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree) : False := by
  have hsup : ∀ i, (P i).natDegree ≤ Finset.univ.sup fun k => (P k).natDegree :=
    fun i => Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ i)
  have hpos : 0 < Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, hi⟩ := hnc
    exact lt_of_lt_of_le hi (hsup i)
  have hex : ∃ i, (P i).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun k => (P k).natDegree
    exact ⟨i, hi.symm⟩
  have IsPolyCoeffNatDegLePred6 : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree + 7 ≤ (Finset.univ.sup fun k => (P k).natDegree) + 0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have h_step_hyp_6248 : ∀ i π, Irreducible π → π ∣ P i → π ^ 7 ∣ P i * 1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1 : X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3 : IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4 : 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5 : 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex IsPolyCoeffNatDegLePred6 one_ne_zero h_step_hyp_6248
  rw [natDegree_one] at this
  omega

def artinGaloisDef_1558 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem artin_galois_eq_zero_lem_418 (n : ℤ) : IsPolynomialRingsIffPred48 (artinGaloisDef_1558 n) = -n := by
  simp [IsPolynomialRingsIffPred48, artinGaloisDef_1558]

theorem artin_galois_ne_zero_lem_376 (n : ℤ) : matrixLinearDef_900 (artinGaloisDef_1558 n) = 0 := by
  simp [matrixLinearDef_900, artinGaloisDef_1558]

theorem artin_galois_ne_zero_lem_220 (n : ℤ) : artinGaloisDef_1558 n ≠ 0 := WithZero.coe_ne_zero

theorem artin_galois_eq_lem_3236 (a b : ℤ) :
    artinGaloisDef_1558 (a + b) = artinGaloisDef_1558 a * artinGaloisDef_1558 b := by
  simp only [artinGaloisDef_1558, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk,
    add_zero]

theorem artin_galois_iff_lem_244 (a b : ℤ) : artinGaloisDef_1558 a ≤ artinGaloisDef_1558 b ↔ a ≤ b := by
  simp [artinGaloisDef_1558, Prod.Lex.toLex_le_toLex]

theorem artin_galois_eq_lem_878 {γ : Γ} (h : γ ≠ 0) (hl : matrixLinearDef_900 γ = 0) :
    γ = artinGaloisDef_1558 (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y : ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [matrixLinearDef_900] at hl
  simp [IsPolynomialRingsIffPred48, artinGaloisDef_1558, hl]

theorem artin_galois_eq_zero_lem_196 : artinGaloisDef_1558 0 = 1 := rfl

theorem artin_galois_iff_lem_790 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by
  rw [← artin_galois_eq_zero_lem_196, artin_galois_eq_zero_lem_418, neg_zero]

theorem artin_galois_iff_lem_224 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : matrixLinearDef_900 γ = 0) (sqrtNormIntegralDef : matrixLinearDef_900 δ = 0) :
    γ ≤ δ ↔ IsPolynomialRingsIffPred48 δ ≤ IsPolynomialRingsIffPred48 γ := by
  rw [artin_galois_eq_lem_878 h1 l1, artin_galois_eq_lem_878 h2 sqrtNormIntegralDef, artin_galois_iff_lem_244,
    artin_galois_eq_zero_lem_418, artin_galois_eq_zero_lem_418, neg_neg, neg_neg, neg_le_neg_iff]

theorem artin_galois_eq_lem_1340 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : matrixLinearDef_900 γ = 0) (sqrtNormIntegralDef : matrixLinearDef_900 δ = 0) :
    IsPolynomialRingsIffPred48 (γ * δ) = IsPolynomialRingsIffPred48 γ + IsPolynomialRingsIffPred48 δ := by
  rw [artin_galois_eq_lem_878 h1 l1, artin_galois_eq_lem_878 h2 sqrtNormIntegralDef, ← artin_galois_eq_lem_3236,
    artin_galois_eq_zero_lem_418, artin_galois_eq_zero_lem_418, artin_galois_eq_zero_lem_418]
  ring

def artinGaloisDef_330 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, matrixLinearDef_900 (w g) = 0) (h_step_hyp_42908 : ∀ g, g ≠ 0 → (N : ℤ) ∣ IsPolynomialRingsIffPred48 (w g)) : Valuation L Γ where
  toFun g := if g = 0 then 0 else artinGaloisDef_1558 (-(IsPolynomialRingsIffPred48 (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, artin_galois_iff_lem_790, Int.zero_ediv, neg_zero,
      artin_galois_eq_zero_lem_196]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      artin_galois_eq_lem_1340 ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (h_step_hyp_42908 a ha), neg_add, artin_galois_eq_lem_3236]
  map_add_le_max' a b := by
    by_cases hab : a + b = 0
    · simp [hab]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, artin_galois_iff_lem_244, neg_le_neg_iff]
    have hN' : (0 : ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      artin_galois_iff_lem_224 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      artin_galois_iff_lem_224 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)

theorem artin_galois_eq_lem_6068 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, matrixLinearDef_900 (w g) = 0) (h_step_hyp_42908 : ∀ g, g ≠ 0 → (N : ℤ) ∣ IsPolynomialRingsIffPred48 (w g)) {g : L} (hg : g ≠ 0) :
    artinGaloisDef_330 w N hN hlg h_step_hyp_42908 g = artinGaloisDef_1558 (-(IsPolynomialRingsIffPred48 (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]

theorem artin_galois_eq_lem_1152 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, matrixLinearDef_900 (w g) = 0) (h_step_hyp_42908 : ∀ g, g ≠ 0 → (N : ℤ) ∣ IsPolynomialRingsIffPred48 (w g)) (g : L) :
    IsPolynomialRingsIffPred48 (artinGaloisDef_330 w N hN hlg h_step_hyp_42908 g) = IsPolynomialRingsIffPred48 (w g) / N := by
  by_cases hg : g = 0
  · subst hg
    have : (artinGaloisDef_330 w N hN hlg h_step_hyp_42908) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [IsPolynomialRingsIffPred48]
  rw [artin_galois_eq_lem_6068 w N hN hlg h_step_hyp_42908 hg, artin_galois_eq_zero_lem_418, neg_neg]

theorem artin_galois_eq_zero_lem_908 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, matrixLinearDef_900 (w g) = 0) (h_step_hyp_42908 : ∀ g, g ≠ 0 → (N : ℤ) ∣ IsPolynomialRingsIffPred48 (w g)) (g : L) :
    matrixLinearDef_900 (artinGaloisDef_330 w N hN hlg h_step_hyp_42908 g) = 0 := by
  by_cases hg : g = 0
  · subst hg
    have : (artinGaloisDef_330 w N hN hlg h_step_hyp_42908) 0 = 0 := map_zero _
    rw [this]; simp [matrixLinearDef_900]
  rw [artin_galois_eq_lem_6068 w N hN hlg h_step_hyp_42908 hg, artin_galois_ne_zero_lem_376]

theorem artin_galois_exists_lem_280 {L : Type} [Field L] (w : Valuation L Γ) (u : Fin 4 → L) :
    ∃ k, norm_le_lem w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩


theorem artin_galois_eq_zero_lem_234 {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j : L →+* F) (e : ℂ →+* K) (hj : ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) (hat : IsWittSubspaceExistsPred316 ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    IsWittSubspaceExistsPred316 K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v core_arithmetic_eq_lem_15176 _ i
  set w : Valuation L Γ := v.comap j with h_step_hyp_24272
  have hwa : ∀ g, w g = v (j g) := fun g => rfl
  have h_step_hyp_30152 : nat_deg_exists_lem v (fun i => j (u i)) i = nat_deg_exists_lem w u i := rfl
  rw [h_step_hyp_30152]
  have hlg : ∀ g, matrixLinearDef_900 (w g) = 0 := fun g => core_arithmetic_eq_lem_15176.1 (j g)
  have hw0 : ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → IsPolynomialRingsIffPred48 (w (a * b)) = IsPolynomialRingsIffPred48 (w a) + IsPolynomialRingsIffPred48 (w b) := fun a b ha hb => by
    rw [map_mul, artin_galois_eq_lem_1340 (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ IsPolynomialRingsIffPred48 (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, artin_galois_iff_lem_790]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, artin_galois_iff_lem_790] at this
        omega }
  obtain ⟨a, hH⟩ := Int.subgroup_cyclic H
  have mem : ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [hH, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hdvd : ∀ g, g ≠ 0 → a ∣ IsPolynomialRingsIffPred48 (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := artin_galois_exists_lem_280 w u
  have h_le_hyp_14824 : ∀ (w' : Valuation L Γ), nat_deg_exists_lem w' u i = IsPolynomialRingsIffPred48 (w' (u i)) - IsPolynomialRingsIffPred48 (norm_le_lem w' u) := fun _ => rfl
  by_cases a0 : a = 0
  · subst a0
    left
    rw [h_le_hyp_14824, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N : ℕ := a.natAbs with h_step_hyp_57466
  have hN : 0 < N := Int.natAbs_pos.2 a0
  have h_step_hyp_42908 : ∀ g, g ≠ 0 → (N : ℤ) ∣ IsPolynomialRingsIffPred48 (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, matrix_linear_exists_lem_1318, h_eq_hyp_1834⟩ : (N : ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := artinGaloisDef_330 w N hN hlg h_step_hyp_42908 with h_step_hyp_49256
  have matrix_linear_eq_lem_1488 : ∀ g, IsPolynomialRingsIffPred48 (w' g) = IsPolynomialRingsIffPred48 (w g) / N := artin_galois_eq_lem_1152 w N hN hlg h_step_hyp_42908
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have matrix_linear_eq_lem_8968 : Place ℂ w' := by
    refine ⟨artin_galois_eq_zero_lem_908 w N hN hlg h_step_hyp_42908, fun c => ?_⟩
    rw [matrix_linear_eq_lem_1488, hwa, hj, core_arithmetic_eq_lem_15176.2, Int.zero_ediv]
  have h1 : ∃ t, IsPolynomialRingsIffPred48 (w' t) = 1 := ⟨t, by rw [matrix_linear_eq_lem_1488, h_eq_hyp_1834, Int.ediv_self hN']⟩
  have hk' : norm_le_lem w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm : w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [artin_galois_iff_lem_224 (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : IsPolynomialRingsIffPred48 (w (u k)) / N ≤ IsPolynomialRingsIffPred48 (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [artin_galois_eq_lem_6068 w N hN hlg h_step_hyp_42908 (hu m),
      artin_galois_eq_lem_6068 w N hN hlg h_step_hyp_42908 (hu k),
      artin_galois_iff_lem_244]
    omega
  have key : nat_deg_exists_lem w u i = N * nat_deg_exists_lem w' u i := by
    rw [h_le_hyp_14824, h_le_hyp_14824, hk, hk', matrix_linear_eq_lem_1488, matrix_linear_eq_lem_1488, mul_sub, Int.mul_ediv_cancel' (h_step_hyp_42908 _ (hu i)),
      Int.mul_ediv_cancel' (h_step_hyp_42908 _ (hu k))]
  rw [key]
  rcases hat w' matrix_linear_eq_lem_8968 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith

theorem artin_galois_exists_lem_328 {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC : MatrixLinearNs232 ℂ L) (j : L →+* F)
    (h_mem_hyp_2430 : ∀ O ∈ points_2 ℂ L, ∃ v : Valuation F Γ, Place K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v : Valuation F Γ, Place K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := polynomial_rings_nonempty_lem_12 hC
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_49218⟩ := h_mem_hyp_2430 O hO
  obtain ⟨⟨t, ht, -⟩, -⟩ := hC
  have key : ∃ g, g ∉ O := by
    by_cases h : t ∈ O
    · obtain ⟨c, hc⟩ := hO.2 t h
      have h0 : t - algebraMap ℂ L c ≠ 0 := fun e =>
        ht (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
      refine ⟨(t - algebraMap ℂ L c)⁻¹, fun hm => ?_⟩
      have h1 := (O.valuation_le_one_iff _).2 hm
      have h2 : O.valuation (t - algebraMap ℂ L c) ≠ 0 := O.valuation.ne_zero_iff.2 h0
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 h2)] at h1
      exact (not_le.2 hc) h1
    · exact ⟨t, h⟩
  obtain ⟨g, hg⟩ := key
  exact ⟨v, core_arithmetic_eq_lem_15176, j g, lt_of_not_ge fun h => hg ((h_step_hyp_49218 g).1 h)⟩

theorem artin_galois_eq_lem_3074 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold IsPolynomialRingsIffPred48
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = _
  ring

theorem artin_galois_ne_zero_lem_120 {a : Γ} (h1 : 1 < a) (hl : matrixLinearDef_900 a = 0) : IsPolynomialRingsIffPred48 a ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold IsPolynomialRingsIffPred48 at h0
  unfold matrixLinearDef_900 at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1

theorem artin_galois_eq_lem_5352 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : nat_deg_exists_lem w (fun k => u k / u 0) i = nat_deg_exists_lem w u i := by
  have hc : w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn : norm_le_lem w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1 : norm_le_lem w (fun k => u k / u 0) = norm_le_lem w u * w (u 0)⁻¹ := by
    unfold norm_le_lem
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold nat_deg_exists_lem
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [artin_galois_eq_lem_3074 ((map_ne_zero w).2 (hu i)) hc, artin_galois_eq_lem_3074 hn hc]
  ring

theorem artin_galois_prop_lem_1030 (h_step_hyp_35444 : CombinatoricsGraphNs30) {K F : Type} [Field K] [Field F] [Algebra K F] (φ : ℂ ≃+* K)
    (D : Derivation K F F) (hF : MatrixLinearNs232 K F) (hD : IsDerivNormExistsPred D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (h_dvd_hyp_98 : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ e = 8) (v : Valuation F Γ) (core_arithmetic_eq_lem_15176 : Place K v)
    (hv1 : ∃ g, 1 < v g) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (j' : F →+* L') (a : Fin 4 → L'),
      MatrixLinearNs232 ℂ L' ∧ genus ℂ L' ≤ 1 ∧ (∀ i, a i ^ 8 = j' (u i / u 0)) ∧
      ∀ c : ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _ : Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA : ∀ c : ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k : K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP : ∀ w : Valuation F Γ, Place K w → Place ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w : Valuation F Γ, Place ℂ w → Place K w := fun w h =>
    ⟨h.1, fun c => by rw [hA']; exact h.2 _⟩
  let D' : Derivation ℂ F F :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c g => by
        simp only [RingHom.id_apply, Algebra.smul_def, hA]
        rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  have hAlg : ∀ x : F, IsAlgebraic ℂ x → IsAlgebraic K x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).2 hp, by
      rw [aeval_def, eval₂_map]; exact e⟩
  have h_step_hyp_2436 : ∀ x : F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h : (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC : MatrixLinearNs232 ℂ F := by
    obtain ⟨⟨t, ht, hfin⟩, halg⟩ := hF
    refine ⟨⟨t, fun h => ht (hAlg t h), ?_⟩, fun x hx => ?_⟩
    · have hsub : ∀ x ∈ K⟮t⟯, x ∈ ℂ⟮t⟯ := by
        intro x hx
        have hle : K⟮t⟯.toSubfield ≤ ℂ⟮t⟯.toSubfield := by
          rw [adjoin_toSubfield]
          refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
          · rintro _ ⟨k, rfl⟩
            rw [hA']
            exact ℂ⟮t⟯.algebraMap_mem _
          · rw [Set.singleton_subset_iff]
            exact mem_adjoin_simple_self ℂ t
        exact hle hx
      let _ : Algebra K⟮t⟯ ℂ⟮t⟯ := RingHom.toAlgebra
        { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have : IsScalarTower K⟮t⟯ ℂ⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite K⟮t⟯ ℂ⟮t⟯ F
    · obtain ⟨c, hc⟩ := halg x (hAlg x hx)
      exact ⟨φ.symm c, (hA' c).symm.trans hc⟩
  have h_finite_hyp_214 : IsDerivNormExistsPred D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat : IsWittSubspaceExistsPred316 ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [artin_galois_eq_lem_5352 w u hu i]
    rcases h_dvd_hyp_98 w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, h_ideal_mem_hyp_64, ha, -⟩ := h_step_hyp_35444 ℂ F D' (fun i => u i / u 0) v hC h_finite_hyp_214 hu'
    (div_self (hu 0)) hat (hP v core_arithmetic_eq_lem_15176) ⟨g, artin_galois_ne_zero_lem_120 hg (core_arithmetic_eq_lem_15176.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, h_ideal_mem_hyp_64, ha, fun c => j.commutes c⟩

theorem artin_galois_eq_of_sum_lem_2 (hL : ArtinGaloisNs780.AbelianHeightsStruct178) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J : L →+* L') (matrix_eq_zero_lem_168 : ∀ c : ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC : MatrixLinearNs232 ℂ L') (hg : genus ℂ L' ≤ 1) (u : Fin 4 → L) (hsum : ∑ i, u i = 0)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (matrix_linear_mem_lem_1702 : ∃ i j, Transcendental ℂ (u i / u j)) (a : Fin 4 → L') (ha : ∀ i, a i ^ 8 = J (u i / u 0)) :
    ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 8)
  have h_step_hyp_20354 : (algebraMap ℂ L' ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0 : J (u 0 / u 0) = 1 := by rw [div_self (coeff_ne_zero_of_val_lem 0), map_one]
  have h_step_hyp_14074 : ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have h_le_hyp_2206 : ArtinGaloisNs780.sum_eq_lem_2612 ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [ArtinGaloisNs780.sum_eq_lem_2612, mul_pow, h_step_hyp_20354, ha, -map_div₀]
  have h_step_hyp_18170 : ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e : J ((u 0 + u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (coeff_ne_zero_of_val_lem 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine h_step_hyp_18170 1 (by decide) ?_
      simp [mul_pow, h_step_hyp_20354, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_step_hyp_18170 2 (by decide) ?_
      simp [mul_pow, h_step_hyp_20354, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_step_hyp_18170 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [h_le_hyp_2206] at h
  · simp [mul_pow, h_step_hyp_20354, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at h_step_hyp_14074
    linear_combination h_step_hyp_14074
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := matrix_linear_mem_lem_1702
    have core_arithmetic_eq_lem_15176 : ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
        fun i => algebraMap ℂ L' (c i) * g := funext hc
    have hw : ∀ i, J (u i / u 0) = algebraMap ℂ L' (ArtinGaloisNs780.sum_eq_lem_2612 c i) * g ^ 8 := by
      intro i
      rw [← congrFun h_le_hyp_2206 i, core_arithmetic_eq_lem_15176]
      fin_cases i <;> simp [ArtinGaloisNs780.sum_eq_lem_2612, mul_pow]
    have hc0 : algebraMap ℂ L' (ArtinGaloisNs780.sum_eq_lem_2612 c 0) * g ^ 8 = 1 := by rw [← hw 0, h0]
    have core_arithmetic_le_lem_1142 : algebraMap ℂ L' (ArtinGaloisNs780.sum_eq_lem_2612 c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk : ∀ i, u i / u 0 = algebraMap ℂ L (ArtinGaloisNs780.sum_eq_lem_2612 c i / ArtinGaloisNs780.sum_eq_lem_2612 c 0) := by
      intro i
      apply J.injective
      rw [matrix_eq_zero_lem_168, hw i, map_div₀, eq_div_iff core_arithmetic_le_lem_1142]
      linear_combination (algebraMap ℂ L' (ArtinGaloisNs780.sum_eq_lem_2612 c i)) * hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem artin_galois_eq_lem_6684 {R R' : Type} [Field R] [Field R'] (f : R →+* R') {u : Fin 4 → R}
    (h : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 u) : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, core_arithmetic_eq_lem_23628]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]

theorem artin_galois_prop_lem_1310 {R : Type} [Field R] {w u : Fin 4 → R} (β : R)
    (hw : ∀ i, β ^ 8 * w i = u i) (h : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 w) : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  refine ⟨σ, α, β * A, β * B, β * C, β * E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β ^ 2 * core_arithmetic_eq_lem_23628
  · linear_combination β ^ 2 * h7

theorem artin_galois_eq_lem_6762 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w : Fin 4 → L)
    (h : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap L L' (w i)) :
    ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  have hm : ∀ (x : L') (c : L), (x ^ 8 = algebraMap L L' c ∨ x ^ 8 = -algebraMap L L' c) →
      x ∈ algebraicClosure L L' := by
    intro x c hx
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 8) (by norm_num) ?_
    rcases hx with hx | hx <;> rw [hx]
    · exact isIntegral_algebraMap
    · exact isIntegral_algebraMap.neg
  have hα : α ∈ algebraicClosure L L' := by
    rw [mem_algebraicClosure_iff']
    refine IsIntegral.of_pow (n := 4) (by norm_num) ?_
    rw [h1, ← map_ofNat (algebraMap L L') 2]
    exact isIntegral_algebraMap
  have hA := hm A _ (Or.inl h2)
  have hB := hm B _ (Or.inl h3)
  have hC := hm C _ (Or.inr h4)
  have hE := hm E _ (Or.inr h5)
  refine ⟨σ, ⟨α, hα⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨E, hE⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm

theorem artin_galois_eq_lem_3278 {L L' : Type} [Field L] [Field L'] (J : L →+* L') (u : Fin 4 → L)
    (hu : u 0 ≠ 0) (h : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => J (u i / u 0)) :
    ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap L L' (u i / u 0) := h
  have hM := artin_galois_eq_lem_6762 _ h'
  let φ : algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := artin_galois_eq_lem_6684 φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine artin_galois_prop_lem_1310 β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]

end ArtinGaloisNs1852

theorem abs_eq_lem_710 : IsCoreArithmeticEqPred32 := by
  intro hG hDf hA hE h_step_hyp_35444 hL L _ _ u hC hg hsum coeff_ne_zero_of_val_lem hoff matrix_linear_mem_lem_1702 hat
  rcases hG ℂ L hC hg (ArtinGaloisNs1852.polynomial_rings_nonempty_lem_12 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, linear_recurrence_eq_lem_228⟩
  · obtain ⟨i, k, hik⟩ := matrix_linear_mem_lem_1702
    have tt := ArtinGaloisNs1852.artin_galois_prop_lem_2604 t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, h_step_hyp_13988⟩ := ArtinGaloisNs1852.irred_exists_lem_6 t ht tt u coeff_ne_zero_of_val_lem
    obtain ⟨s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩ := ArtinGaloisNs1852.artin_galois_prop_of_irred_sum_lem t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop h_step_hyp_13988 (ArtinGaloisNs1852.artin_galois_ne_zero_lem_314 t ht tt) (ArtinGaloisNs1852.nat_deg_ne_zero_lem_10 t ht tt)
    exact (ArtinGaloisNs1852.artin_galois_not_of_irred_nat_deg_lem hDf P h0 s1 s2 hcop witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560).elim
  · obtain ⟨φ⟩ := ArtinGaloisNs1852.artin_galois_le_lem_3078
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, h_mem_hyp_2430⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 linear_recurrence_eq_lem_228
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := q rfl
    have h_step_hyp_47218 := ArtinGaloisNs1852.artin_galois_eq_zero_lem_234 j φ.toRingHom hj u coeff_ne_zero_of_val_lem hat
    have inj := j.injective
    have IsSubmoduleMatrixMatrixIffPred : LevelSeven.CoreArithmeticOneNs D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (coeff_ne_zero_of_val_lem i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := matrix_linear_mem_lem_1702
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := witt_subspace_eq_lem_336.ker _ h0
        rw [← map_div₀] at hc
        have e1 : u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have h_dvd_hyp_98 := hE (PadicAlgCl 2) F D (fun i => j (u i)) IsSubmoduleMatrixMatrixIffPred witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 h_step_hyp_47218
    obtain ⟨v, core_arithmetic_eq_lem_15176, hv1⟩ := ArtinGaloisNs1852.artin_galois_exists_lem_328 hC j h_mem_hyp_2430
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := ArtinGaloisNs1852.artin_galois_prop_lem_1030 h_step_hyp_35444 φ D core_arithmetic_exists_lem_182 witt_subspace_eq_lem_336
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (coeff_ne_zero_of_val_lem i)) h_dvd_hyp_98 v core_arithmetic_eq_lem_15176 hv1
    have matrix_eq_zero_lem_168 : ∀ c : ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have h_mem_hyp_1824 := ArtinGaloisNs1852.artin_galois_eq_of_sum_lem_2 hL (j'.comp j) matrix_eq_zero_lem_168 hC' hg' u hsum coeff_ne_zero_of_val_lem hoff matrix_linear_mem_lem_1702 a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact ArtinGaloisNs1852.artin_galois_eq_lem_3278 (j'.comp j) u (coeff_ne_zero_of_val_lem 0) h_mem_hyp_1824

end Arithmetic2.CoreArithmeticNs862
