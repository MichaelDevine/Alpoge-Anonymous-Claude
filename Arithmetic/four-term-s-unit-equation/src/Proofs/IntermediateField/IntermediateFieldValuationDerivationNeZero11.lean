import Proofs.Valuation.ValuationDerivationAlgHom4

noncomputable section

namespace aux_sym_5167.AuxNs1603

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426
open Equiv

namespace aux_sym_6425

open Polynomial IntermediateField

theorem aeval_lem_71 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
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

theorem alg_hom_lt_of_valuation_lem_19 {k L G : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero G]
    (v : Valuation L G) (hk : ∀ c : k, c ≠ 0 → v (algebraMap k L c) = 1) {t : L} (ht : Transcendental k t)
    [FiniteDimensional k⟮t⟯ L] (h1 : v t < 1) {y : L} (hy : v y ≤ 1) : ∃ c : k, v (y - algebraMap k L c) < 1 := by
  by_contra h
  have h2 : ∀ c : k, v (y - algebraMap k L c) = 1 := fun c => le_antisymm (v.map_sub_le hy (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (le_of_not_gt fun b => h ⟨c, b⟩)
  have h3 := fun P h0 => aeval_lem_71 v hk h2 _ P h0 rfl
  have h4 : Transcendental k y := fun ⟨P, h0, e⟩ => by simpa [e] using h3 P h0
  have h5 : ∀ g : Algebra.adjoin k {y}, g ≠ 0 → v (algebraMap _ L g) = 1 := by
    rintro ⟨g, hg⟩ aux_sym_6713
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨P, rfl⟩ := hg
    exact h3 P fun e => aux_sym_6713 (Subtype.ext (by simp [e]))
  have aux_sym_10106 : IsAlgebraic (Algebra.adjoin k {y}) t :=
    .adjoin_singleton ht h4 (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic y))
  obtain ⟨P, h0, e⟩ := aux_sym_10106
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
  have h_step_21241 := h5 (Q.coeff 0) fun z => hd (X_dvd_iff.2 z)
  rw [eq_neg_of_add_eq_zero_right e, Valuation.map_neg, map_mul] at h_step_21241
  exact (mul_lt_one_of_lt_of_le h1 h7).ne h_step_21241

theorem aux_sym_9495 {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (h : AuxNs699 k L) :
    (aux_decl_252 k L).Nonempty := by
  obtain ⟨⟨t, ht, _⟩, -⟩ := h
  let s : (aeval t : k[X] →ₐ[k] L).range.toSubring := ⟨t, X, aeval_X t⟩
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span {s}) (fun e => by
    obtain ⟨⟨_, P, rfl⟩, hP⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    have e1 : t * aeval t P = 1 := congrArg Subtype.val hP
    exact ht ⟨X * P - 1, fun z => by simpa using congrArg (eval 0) z, by simp [e1]⟩)
  have h3 : ∀ c : k, algebraMap k L c ∈ B := fun c => h1 ⟨C c, aeval_C t c⟩
  refine ⟨B, h3, fun y hy => alg_hom_lt_of_valuation_lem_19 B.valuation (fun c hc => le_antisymm ((B.valuation_le_one_iff _).2 (h3 c)) ?_) ht
    (B.mem_nonunits_iff.1 (h2 ⟨s, Ideal.mem_span_singleton_self s, rfl⟩)) ((B.valuation_le_one_iff _).2 hy)⟩
  have := (B.valuation_le_one_iff _).2 (h3 c⁻¹)
  rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (B.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)))] at this

theorem aux_lem_27267 : Nonempty (ℂ ≃+* PadicAlgCl 2) := by
  have h1 : Cardinal.mk ℚ_[2] ≤ Cardinal.continuum :=
    Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[2]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[2] (PadicAlgCl 2)).injective)
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[2] (PadicAlgCl 2)).trans (max_le h1 Cardinal.aleph0_le_continuum)

theorem complex_lem_320 {L : Type} [Field L] [Algebra ℂ L] (t x : L) (ht : ℂ⟮t⟯ = ⊤)
    (hx : Transcendental ℂ x) : Transcendental ℂ t := by
  intro h
  apply hx
  have : FiniteDimensional ℂ ℂ⟮t⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  have hxm : x ∈ ℂ⟮t⟯ := ht ▸ IntermediateField.mem_top
  exact (IsAlgebraic.of_finite ℂ (⟨x, hxm⟩ : ℂ⟮t⟯)).algHom (IntermediateField.val _)

def auxDef_2969 : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun n := Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    show toLex ((0 : ℝ), a.toAdd + b.toAdd) = toLex ((0 : ℝ), a.toAdd) + toLex ((0 : ℝ), b.toAdd)
    rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem aux_mono_lem_107 : Monotone auxDef_2969 := by
  intro a b h
  show toLex ((0 : ℝ), a.toAdd) ≤ toLex ((0 : ℝ), b.toAdd)
  exact Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨rfl, h⟩)

theorem aux_eq_zero_lem_603 (γ : WithZero (Multiplicative ℤ)) :
    aux_sym_6360 (WithZero.map' auxDef_2969 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [aux_sym_6360]
  · rw [← WithZero.coe_unzero h, WithZero.map'_coe, aux_sym_6360, dif_neg WithZero.coe_ne_zero,
      WithZero.unzero_coe]
    rfl

theorem exp_eq_lem_52 (n : ℤ) :
    aux_sym_9748 (WithZero.map' auxDef_2969 (WithZero.exp n)) = -n := by
  show aux_sym_9748 (WithZero.map' auxDef_2969 ((Multiplicative.ofAdd n : Multiplicative ℤ) :
    WithZero (Multiplicative ℤ))) = -n
  rw [WithZero.map'_coe, aux_sym_9748, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem exp_eq_of_poly_ideal_lem (c : ℂ) (Q : ℂ[X]) (hQ : Q ≠ 0)
    (v : IsDedekindDomain.HeightOneSpectrum ℂ[X]) (aux_sym_6589 : v.asIdeal = Ideal.span {X - C c}) :
    v.intValuation Q = WithZero.exp (-(Q.rootMultiplicity c : ℤ)) := by
  have key : ∀ n : ℕ, n ≤ (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {Q})).factors ↔
      n ≤ Q.rootMultiplicity c := by
    intro n
    rw [le_rootMultiplicity_iff hQ, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← aux_sym_6589,
      ← v.intValuation_le_pow_iff_mem, v.intValuation_if_neg hQ, WithZero.exp_le_exp,
      neg_le_neg_iff, Nat.cast_le]
  rw [v.intValuation_if_neg hQ, Nat.le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)]

theorem valuation_poly_ne_zero_lem_2 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) (c : ℂ) : ∃ v : Valuation L Γ, aux_sym_9762 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → aux_sym_9748 (v (aeval t Q)) = Q.rootMultiplicity c := by
  have aux_sym_8036 : ∀ Q : ℂ[X], Q ≠ 0 → aeval t Q ≠ 0 := fun Q hQ h =>
    hQ (transcendental_iff.1 tt Q h)
  let e := RatFunc.liftAlgHom (aeval t : ℂ[X] →ₐ[ℂ] L)
    (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (aux_sym_8036 Q (nonZeroDivisors.ne_zero hQ)))
  have he : ∀ Q : ℂ[X], e (algebraMap ℂ[X] (RatFunc ℂ) Q) = aeval t Q := fun Q => by
    simpa using RatFunc.liftAlgHom_apply_div (aeval t : ℂ[X] →ₐ[ℂ] L)
      (fun Q hQ => mem_nonZeroDivisors_of_ne_zero (aux_sym_8036 Q (nonZeroDivisors.ne_zero hQ))) Q 1
  have hsurj : Function.Surjective e := fun x => by
    have h1 : ℂ⟮t⟯ ≤ e.fieldRange := IntermediateField.adjoin_simple_le_iff.2
      (AlgHom.mem_fieldRange.2 ⟨algebraMap ℂ[X] (RatFunc ℂ) X, by rw [he, aeval_X]⟩)
    rw [ht] at h1
    exact AlgHom.mem_fieldRange.1 (h1 IntermediateField.mem_top)
  let E : RatFunc ℂ ≃+* L := RingEquiv.ofBijective e ⟨e.toRingHom.injective, hsurj⟩
  let P : IsDedekindDomain.HeightOneSpectrum ℂ[X] :=
    ⟨Ideal.span {X - C c}, (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c),
      by simp [X_sub_C_ne_zero]⟩
  let w : Valuation L Γ := ((P.valuation (RatFunc ℂ)).map (WithZero.map' auxDef_2969)
    (WithZero.map'_mono aux_mono_lem_107)).comap (E.symm : L →+* RatFunc ℂ)
  have hw : ∀ Q : ℂ[X], Q ≠ 0 → aux_sym_9748 (w (aeval t Q)) = Q.rootMultiplicity c := by
    intro Q hQ
    have h1 : E.symm (aeval t Q) = algebraMap ℂ[X] (RatFunc ℂ) Q := E.symm_apply_eq.2 (he Q).symm
    show aux_sym_9748 (WithZero.map' auxDef_2969 (P.valuation (RatFunc ℂ) (E.symm (aeval t Q)))) = _
    rw [h1, P.valuation_of_algebraMap, exp_eq_of_poly_ideal_lem c Q hQ P rfl, exp_eq_lem_52,
      neg_neg]
  refine ⟨w, ⟨fun g => aux_eq_zero_lem_603 _, fun a => ?_⟩, hw⟩
  rcases eq_or_ne a 0 with rfl | h
  · simp [aux_sym_9748]
  · rw [← aeval_C t a, hw _ (C_ne_zero.2 h), rootMultiplicity_C, Nat.cast_zero]

theorem aux_eq_lem_14552 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_zero_lem_926 : aux_sym_9748 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  unfold aux_sym_9748
  rw [dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_one, ofLex_zero, Prod.snd_zero, neg_zero]

theorem valuation_poly_ne_zero_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
    (tt : Transcendental ℂ t) : ∃ v : Valuation L Γ, aux_sym_9762 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → aux_sym_9748 (v (aeval t Q)) = -(Q.natDegree : ℤ) := by
  have t0 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  have hs : ℂ⟮t⁻¹⟯ = ⊤ := by
    refine top_le_iff.1 (ht ▸ (IntermediateField.adjoin_simple_le_iff.2 ?_))
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
  have aux_sym_7758 : Transcendental ℂ t⁻¹ := fun h => tt (IsAlgebraic.inv_iff.1 h)
  obtain ⟨v, aux_sym_6589, hQ⟩ := valuation_poly_ne_zero_lem_2 t⁻¹ hs aux_sym_7758 0
  refine ⟨v, aux_sym_6589, fun Q h_step_17208 => ?_⟩
  let _ : Invertible t := invertibleOfNonzero t0
  have e : aeval t Q = aeval t⁻¹ Q.reverse * t ^ Q.natDegree := by
    rw [aeval_def, aeval_def, ← invOf_eq_inv, eval₂_reverse_mul_pow]
  have aux_sym_6612 : Q.reverse ≠ 0 := fun z => h_step_17208 (reverse_eq_zero.1 z)
  have h1 : aux_sym_9748 (v (aeval t⁻¹ Q.reverse)) = 0 := by
    rw [hQ _ aux_sym_6612, Nat.cast_eq_zero]
    refine rootMultiplicity_eq_zero fun h => ?_
    rw [IsRoot, ← coeff_zero_eq_eval_zero, coeff_zero_reverse] at h
    exact h_step_17208 (leadingCoeff_eq_zero.1 h)
  have h2 : aux_sym_9748 (v t⁻¹) = 1 := by
    have aux_sym_2140 : rootMultiplicity (0 : ℂ) X = 1 := by
      simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℂ))
    rw [← aeval_X (R := ℂ) t⁻¹, hQ X X_ne_zero, aux_sym_2140, Nat.cast_one]
  have aux_sym_3879 : v t ≠ 0 := (v.ne_zero_iff).2 t0
  have h_step_19023 : v t⁻¹ ≠ 0 := (v.ne_zero_iff).2 (inv_ne_zero t0)
  have h3 : aux_sym_9748 (v t) = -1 := by
    have := aux_eq_lem_14552 aux_sym_3879 h_step_19023
    rw [← map_mul, mul_inv_cancel₀ t0, map_one, h2] at this
    have aux_sym_9003 := aux_eq_zero_lem_926
    omega
  have h4 : ∀ n : ℕ, aux_sym_9748 (v (t ^ n)) = -(n : ℤ) := by
    intro n
    induction n with
    | zero => simp [aux_eq_zero_lem_926]
    | succ n ih =>
      rw [pow_succ, map_mul, aux_eq_lem_14552 ((v.ne_zero_iff).2 (pow_ne_zero _ t0)) aux_sym_3879, ih,
        h3]
      push_cast; ring
  have a0 : aeval t⁻¹ Q.reverse ≠ 0 := by
    intro z
    have := e
    rw [z, zero_mul] at this
    exact h_step_17208 (by
      by_contra q0
      exact tt ⟨Q, q0, this⟩)
  rw [e, map_mul, aux_eq_lem_14552 ((v.ne_zero_iff).2 a0)
    ((v.ne_zero_iff).2 (pow_ne_zero _ t0)), h1, h4, zero_add]

theorem poly_complex_ne_zero_lem_8 {L : Type} [Field L] [Algebra ℂ L] (t : L) (ht : ℂ⟮t⟯ = ⊤)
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
  obtain ⟨Q, h_step_17269⟩ : ∃ Q : ℂ[X], Q = ∏ k, s k := ⟨_, rfl⟩
  have hQ : aeval t Q ≠ 0 := by
    rw [h_step_17269, map_prod]; exact Finset.prod_ne_zero_iff.2 fun k _ => hs k
  have h_step_1129 : ∀ i, u i = aeval t (R i) / aeval t Q := fun i => by
    have hp : aeval t Q = aeval t (s i) * ∏ k ∈ Finset.univ.erase i, aeval t (s k) := by
      rw [h_step_17269, map_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have aux_sym_8036 : ∏ k ∈ Finset.univ.erase i, aeval t (s k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hs k
    rw [hp, hrs i, hR i, map_mul, map_prod, mul_div_mul_right _ _ aux_sym_8036]
  obtain ⟨S, hRS, hS1⟩ := Finset.extract_gcd R (Finset.univ_nonempty (α := Fin 4))
  have h_step_12408 : R 0 ≠ 0 := fun e => hu 0 (by rw [h_step_1129 0, e, map_zero, zero_div])
  have hG : Finset.univ.gcd R ≠ 0 := fun e => h_step_12408 (by rw [hRS 0 (Finset.mem_univ _), e, zero_mul])
  have h_step_6257 : aeval t (Finset.univ.gcd R) ≠ 0 := fun e => tt ⟨_, hG, e⟩
  have hu' : ∀ i, u i = aeval t (Finset.univ.gcd R) / aeval t Q * aeval t (S i) := fun i => by
    rw [h_step_1129 i, hRS i (Finset.mem_univ _), map_mul, mul_div_right_comm]
  refine ⟨aeval t (Finset.univ.gcd R) / aeval t Q, S, div_ne_zero h_step_6257 hQ, fun i e => hu i ?_,
    fun π hπ => ?_, hu'⟩
  · rw [hu' i, e, map_zero, mul_zero]
  · by_contra h
    simp only [not_exists, not_not] at h
    exact hπ.not_isUnit (isUnit_of_dvd_one (hS1 ▸ Finset.dvd_gcd fun b _ => h b))

theorem aux_eq_lem_9120 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem aux_le_lem_6010 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : aux_sym_6360 a = aux_sym_6360 b) (h : a ≤ b) :
    aux_sym_9748 b ≤ aux_sym_9748 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · linarith

theorem le_of_valuation_poly_lem_4 {L : Type} [Field L] [Algebra ℂ L] (t : L) (u : Fin 4 → L) (g : L)
    (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (hP : ∀ i, aeval t (P i) ≠ 0)
    (h_step_12339 : ∀ i, u i = g * aeval t (P i)) (v : Valuation L Γ) (aux_sym_6589 : aux_sym_9762 ℂ v) (m : Fin 4 → ℤ)
    (hm : ∀ i, aux_sym_9748 (v (aeval t (P i))) = m i) :
    ∃ k, (∀ j, m k ≤ m j) ∧ ∀ i, aux_sym_61 v u i = m i - m k := by
  have aux_sym_8036 : ∀ i, v (aeval t (P i)) ≠ 0 := fun i => v.ne_zero_iff.2 (hP i)
  have aux_sym_9042 : v g ≠ 0 := v.ne_zero_iff.2 hg
  have hu : ∀ i, aux_sym_9748 (v (u i)) = aux_sym_9748 (v g) + m i := fun i => by
    rw [h_step_12339, map_mul, aux_eq_lem_9120 aux_sym_9042 (aux_sym_8036 i), hm]
  have hu0 : ∀ i, v (u i) ≠ 0 := fun i => by rw [h_step_12339, map_mul]; exact mul_ne_zero aux_sym_9042 (aux_sym_8036 i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => v (u i)
  have hA : aux_sym_4 v u = v (u k) := hk
  refine ⟨k, fun j => ?_, fun i => ?_⟩
  · have hle : v (u j) ≤ v (u k) := hk ▸ Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ j)
    have := aux_le_lem_6010 (hu0 j) (hu0 k) (by rw [aux_sym_6589.1, aux_sym_6589.1]) hle
    rw [hu, hu] at this; linarith
  · simp only [aux_sym_61, hA, hu]; ring

theorem poly_complex_ne_zero_of_valuation_lem {L : Type} [Field L] [Algebra ℂ L] (t : L) (tt : Transcendental ℂ t)
    (u : Fin 4 → L) (hsum : ∑ i, u i = 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (aux_sym_6778 : ∃ i j, Transcendental ℂ (u i / u j)) (hat : auxDef_14074 ℂ u fun _ e => e = 0 ∨ 7 ≤ e)
    (g : L) (P : Fin 4 → ℂ[X]) (hg : g ≠ 0) (h0 : ∀ i, P i ≠ 0)
    (hcop : ∀ π : ℂ[X], Irreducible π → ∃ i, ¬ π ∣ P i) (h_step_12339 : ∀ i, u i = g * aeval t (P i))
    (hA : ∀ c : ℂ, ∃ v : Valuation L Γ, aux_sym_9762 ℂ v ∧
      ∀ Q : ℂ[X], Q ≠ 0 → aux_sym_9748 (v (aeval t Q)) = Q.rootMultiplicity c)
    (hB : ∃ v : Valuation L Γ, aux_sym_9762 ℂ v ∧ ∀ Q : ℂ[X], Q ≠ 0 → aux_sym_9748 (v (aeval t Q)) = -(Q.natDegree : ℤ)) :
    ∑ i, P i = 0 ∧ (∀ i j, i ≠ j → P i + P j ≠ 0) ∧ (∃ i, 0 < (P i).natDegree) ∧
      (∀ i (c : ℂ), (P i).rootMultiplicity c = 0 ∨ 7 ≤ (P i).rootMultiplicity c) ∧
      ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
        (P i).natDegree + 7 ≤ Finset.univ.sup fun k => (P k).natDegree := by
  have hP : ∀ i, aeval t (P i) ≠ 0 := fun i e => tt ⟨P i, h0 i, e⟩
  have aux_sym_9449 : t ≠ 0 := fun z => tt (z ▸ isAlgebraic_zero)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hs
    refine tt ⟨_, hs, ?_⟩
    have : g * aeval t (∑ i, P i) = 0 := by
      rw [map_sum, Finset.mul_sum]; simp only [← h_step_12339]; exact hsum
    exact (mul_eq_zero.1 this).resolve_left hg
  · intro i j hij hs
    apply hoff i j hij
    rw [h_step_12339, h_step_12339, ← mul_add, ← map_add, hs, map_zero, mul_zero]
  · by_contra hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := aux_sym_6778
    have hc : ∀ k, P k = C ((P k).coeff 0) := fun k =>
      eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hn k))
    have hu' : ∀ k, u k = g * algebraMap ℂ L ((P k).coeff 0) := fun k => by
      rw [h_step_12339 k, ← aeval_C t, ← hc k]
    apply hij
    rw [hu' i, hu' j, mul_div_mul_left _ _ hg, ← map_div₀]
    exact isAlgebraic_algebraMap _
  · intro i c
    obtain ⟨v, aux_sym_6589, h_step_41411⟩ := hA c
    obtain ⟨k, hk, ho⟩ := le_of_valuation_poly_lem_4 t u g P hg hP h_step_12339 v aux_sym_6589
      (fun i => ((P i).rootMultiplicity c : ℤ)) (fun i => h_step_41411 _ (h0 i))
    obtain ⟨aux_sym_5270, aux_sym_6142⟩ := hcop _ (irreducible_X_sub_C c)
    have m0 : (P aux_sym_5270).rootMultiplicity c = 0 :=
      rootMultiplicity_eq_zero fun r => aux_sym_6142 (dvd_iff_isRoot.2 r)
    have h_step_3248 := hk aux_sym_5270
    simp only [m0] at h_step_3248
    have h1 : aux_sym_9748 (v (aeval t (X - C c))) = 1 := by
      rw [h_step_41411 _ (X_sub_C_ne_zero c), rootMultiplicity_X_sub_C_self]; rfl
    have := hat v aux_sym_6589 ⟨_, h1⟩ i
    beta_reduce at this
    rw [ho] at this
    omega
  · intro i
    obtain ⟨v, aux_sym_6589, h_step_41411⟩ := hB
    obtain ⟨k, hk, ho⟩ := le_of_valuation_poly_lem_4 t u g P hg hP h_step_12339 v aux_sym_6589
      (fun i => -((P i).natDegree : ℤ)) (fun i => h_step_41411 _ (h0 i))
    have hd : (P k).natDegree = Finset.univ.sup fun k => (P k).natDegree := by
      refine le_antisymm (Finset.le_sup (f := fun k => (P k).natDegree) (Finset.mem_univ k))
        (Finset.sup_le fun j _ => ?_)
      have := hk j
      omega
    have hx : v t ≠ 0 := v.ne_zero_iff.2 aux_sym_9449
    have htv : aux_sym_9748 (v t) = -1 := by
      have := h_step_41411 X X_ne_zero
      rw [aeval_X, natDegree_X] at this
      exact this
    have aux_sym_9003 : aux_sym_9748 (1 : Γ) = 0 := by simp [aux_sym_9748]; rfl
    have aux_sym_799 : aux_sym_9748 (v t⁻¹) = 1 := by
      have e := aux_eq_lem_9120 hx (inv_ne_zero hx)
      rw [mul_inv_cancel₀ hx, aux_sym_9003, htv] at e
      rw [map_inv₀]; omega
    have := hat v aux_sym_6589 ⟨_, aux_sym_799⟩ i
    beta_reduce at this
    rw [ho] at this
    rw [← hd]
    omega

theorem of_poly_complex_lem_8 (hD : auxDef_3405) (P : Fin 4 → ℂ[X]) (h0 : ∀ i, P i ≠ 0) (hs : ∑ i, P i = 0)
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
  have aux_sym_8921 : ∀ i, (P i).natDegree = (Finset.univ.sup fun k => (P k).natDegree) ∨
      ((P i).natDegree < (Finset.univ.sup fun k => (P k).natDegree) ∧
        (P i).natDegree + 7 ≤ (Finset.univ.sup fun k => (P k).natDegree) + 0) := by
    intro i
    rcases hd i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega⟩
  have h_step_5457 : ∀ i π, Irreducible π → π ∣ P i → π ^ 7 ∣ P i * 1 := by
    intro i π hπ hdvd
    rw [mul_one]
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root π (degree_pos_of_irreducible hπ).ne'
    have h1 : X - C c ∣ π := dvd_iff_isRoot.2 hc
    have h2 := (irreducible_X_sub_C c).associated_of_dvd hπ h1
    have h3 : IsRoot (P i) c := dvd_iff_isRoot.1 (h1.trans hdvd)
    have h4 : 0 < rootMultiplicity c (P i) := (rootMultiplicity_pos (h0 i)).2 h3
    have h5 : 7 ≤ rootMultiplicity c (P i) := (hm i c).resolve_left h4.ne'
    exact (h2.pow_pow (n := 7)).dvd_iff_dvd_left.1 ((le_rootMultiplicity_iff (h0 i)).1 h5)
  have := hD ℂ P 1 _ 0 hs h0 hoff hcop hpos hex aux_sym_8921 one_ne_zero h_step_5457
  rw [natDegree_one] at this
  omega

def auxDef_13568 (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_eq_lem_7208 (n : ℤ) : aux_sym_9748 (auxDef_13568 n) = -n := by
  simp [aux_sym_9748, auxDef_13568]

theorem aux_eq_zero_lem_988 (n : ℤ) : aux_sym_6360 (auxDef_13568 n) = 0 := by
  simp [aux_sym_6360, auxDef_13568]

theorem aux_ne_zero_lem_328 (n : ℤ) : auxDef_13568 n ≠ 0 := WithZero.coe_ne_zero

theorem aux_eq_lem_5292 (a b : ℤ) :
    auxDef_13568 (a + b) = auxDef_13568 a * auxDef_13568 b := by
  simp only [auxDef_13568, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add, Prod.mk_add_mk,
    add_zero]

theorem aux_iff_lem_680 (a b : ℤ) : auxDef_13568 a ≤ auxDef_13568 b ↔ a ≤ b := by
  simp [auxDef_13568, Prod.Lex.toLex_le_toLex]

theorem aux_eq_lem_1542 {γ : Γ} (h : γ ≠ 0) (hl : aux_sym_6360 γ = 0) :
    γ = auxDef_13568 (-aux_sym_9748 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ y : ℝ × ℤ, Multiplicative.ofAdd (toLex y) = x :=
    ⟨ofLex (Multiplicative.toAdd x), rfl⟩
  simp [aux_sym_6360] at hl
  simp [aux_sym_9748, auxDef_13568, hl]

theorem aux_eq_lem_3830 : auxDef_13568 0 = 1 := rfl

theorem aux_eq_zero_lem_1960 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← aux_eq_lem_3830, aux_eq_lem_7208, neg_zero]

theorem aux_iff_lem_652 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : aux_sym_6360 γ = 0) (aux_sym_1247 : aux_sym_6360 δ = 0) :
    γ ≤ δ ↔ aux_sym_9748 δ ≤ aux_sym_9748 γ := by
  rw [aux_eq_lem_1542 h1 l1, aux_eq_lem_1542 h2 aux_sym_1247, aux_iff_lem_680,
    aux_eq_lem_7208, aux_eq_lem_7208, neg_neg, neg_neg, neg_le_neg_iff]

theorem aux_eq_lem_2341 {γ δ : Γ} (h1 : γ ≠ 0) (h2 : δ ≠ 0) (l1 : aux_sym_6360 γ = 0) (aux_sym_1247 : aux_sym_6360 δ = 0) :
    aux_sym_9748 (γ * δ) = aux_sym_9748 γ + aux_sym_9748 δ := by
  rw [aux_eq_lem_1542 h1 l1, aux_eq_lem_1542 h2 aux_sym_1247, ← aux_eq_lem_5292,
    aux_eq_lem_7208, aux_eq_lem_7208, aux_eq_lem_7208]
  ring

def valuationDef_5 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, aux_sym_6360 (w g) = 0) (h_step_37899 : ∀ g, g ≠ 0 → (N : ℤ) ∣ aux_sym_9748 (w g)) : Valuation L Γ where
  toFun g := if g = 0 then 0 else auxDef_13568 (-(aux_sym_9748 (w g) / N))
  map_zero' := by simp
  map_one' := by
    simp only [one_ne_zero, ↓reduceIte, map_one, aux_eq_zero_lem_1960, Int.zero_ediv, neg_zero,
      aux_eq_lem_3830]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte]
    rw [map_mul,
      aux_eq_lem_2341 ((w.ne_zero_iff).2 ha) ((w.ne_zero_iff).2 hb) (hlg a) (hlg b),
      Int.add_ediv_of_dvd_left (h_step_37899 a ha), neg_add, aux_eq_lem_5292]
  map_add_le_max' a b := by
    by_cases hab : a + b = 0
    · simp [hab]
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ha, hb, hab, ↓reduceIte, le_max_iff, aux_iff_lem_680, neg_le_neg_iff]
    have hN' : (0 : ℤ) ≤ N := by positivity
    have e := w.map_add a b
    rw [le_max_iff,
      aux_iff_lem_652 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 ha) (hlg _) (hlg _),
      aux_iff_lem_652 ((w.ne_zero_iff).2 hab) ((w.ne_zero_iff).2 hb) (hlg _) (hlg _)] at e
    rcases e with e | e
    · exact Or.inl (Int.ediv_le_ediv (by omega) e)
    · exact Or.inr (Int.ediv_le_ediv (by omega) e)

theorem eq_of_valuation_lem_269 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, aux_sym_6360 (w g) = 0) (h_step_37899 : ∀ g, g ≠ 0 → (N : ℤ) ∣ aux_sym_9748 (w g)) {g : L} (hg : g ≠ 0) :
    valuationDef_5 w N hN hlg h_step_37899 g = auxDef_13568 (-(aux_sym_9748 (w g) / N)) := by
  show (if g = 0 then _ else _) = _
  simp only [hg, ↓reduceIte]

theorem eq_of_valuation_lem_41 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, aux_sym_6360 (w g) = 0) (h_step_37899 : ∀ g, g ≠ 0 → (N : ℤ) ∣ aux_sym_9748 (w g)) (g : L) :
    aux_sym_9748 (valuationDef_5 w N hN hlg h_step_37899 g) = aux_sym_9748 (w g) / N := by
  by_cases hg : g = 0
  · subst hg
    have : (valuationDef_5 w N hN hlg h_step_37899) 0 = 0 := map_zero _
    rw [this, map_zero]; simp [aux_sym_9748]
  rw [eq_of_valuation_lem_269 w N hN hlg h_step_37899 hg, aux_eq_lem_7208, neg_neg]

theorem eq_zero_of_valuation_lem_38 {L : Type} [Field L] (w : Valuation L Γ) (N : ℕ) (hN : 0 < N)
    (hlg : ∀ g, aux_sym_6360 (w g) = 0) (h_step_37899 : ∀ g, g ≠ 0 → (N : ℤ) ∣ aux_sym_9748 (w g)) (g : L) :
    aux_sym_6360 (valuationDef_5 w N hN hlg h_step_37899 g) = 0 := by
  by_cases hg : g = 0
  · subst hg
    have : (valuationDef_5 w N hN hlg h_step_37899) 0 = 0 := map_zero _
    rw [this]; simp [aux_sym_6360]
  rw [eq_of_valuation_lem_269 w N hN hlg h_step_37899 hg, aux_eq_zero_lem_988]

theorem eq_of_valuation_lem_112 {L : Type} [Field L] (w : Valuation L Γ) (u : Fin 4 → L) :
    ∃ k, aux_sym_4 w u = w (u k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  exact ⟨k, hk⟩


theorem eq_zero_of_ring_hom_alg_hom_lem {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (j : L →+* F) (e : ℂ →+* K) (hj : ∀ c, j (algebraMap ℂ L c) = algebraMap K F (e c))
    (u : Fin 4 → L) (hu : ∀ i, u i ≠ 0) (hat : auxDef_14074 ℂ u fun _ e => e = 0 ∨ 7 ≤ e) :
    auxDef_14074 K (fun i => j (u i)) fun _ e => e = 0 ∨ 7 ≤ e := by
  intro v aux_sym_6589 _ i
  set w : Valuation L Γ := v.comap j with h_step_21501
  have hwa : ∀ g, w g = v (j g) := fun g => rfl
  have h_step_26621 : aux_sym_61 v (fun i => j (u i)) i = aux_sym_61 w u i := rfl
  rw [h_step_26621]
  have hlg : ∀ g, aux_sym_6360 (w g) = 0 := fun g => aux_sym_6589.1 (j g)
  have hw0 : ∀ g, g ≠ 0 → w g ≠ 0 := fun g hg => (w.ne_zero_iff).2 hg
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → aux_sym_9748 (w (a * b)) = aux_sym_9748 (w a) + aux_sym_9748 (w b) := fun a b ha hb => by
    rw [map_mul, aux_eq_lem_2341 (hw0 a ha) (hw0 b hb) (hlg a) (hlg b)]
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ g, g ≠ 0 ∧ aux_sym_9748 (w g) = n}
      zero_mem' := ⟨1, one_ne_zero, by rw [map_one, aux_eq_zero_lem_1960]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_ne_zero ha hb, hmul a b ha hb⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        have := hmul a a⁻¹ ha (inv_ne_zero ha)
        rw [mul_inv_cancel₀ ha, map_one, aux_eq_zero_lem_1960] at this
        omega }
  obtain ⟨a, hH⟩ := Int.subgroup_cyclic H
  have mem : ∀ n, n ∈ H ↔ a ∣ n := fun n => by
    rw [hH, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hdvd : ∀ g, g ≠ 0 → a ∣ aux_sym_9748 (w g) := fun g hg => (mem _).1 ⟨g, hg, rfl⟩
  obtain ⟨k, hk⟩ := eq_of_valuation_lem_112 w u
  have h_step_53778 : ∀ (w' : Valuation L Γ), aux_sym_61 w' u i = aux_sym_9748 (w' (u i)) - aux_sym_9748 (aux_sym_4 w' u) := fun _ => rfl
  by_cases a0 : a = 0
  · subst a0
    left
    rw [h_step_53778, hk, zero_dvd_iff.1 (hdvd _ (hu i)), zero_dvd_iff.1 (hdvd _ (hu k)), sub_zero]
  set N : ℕ := a.natAbs with h_step_50861
  have hN : 0 < N := Int.natAbs_pos.2 a0
  have h_step_37899 : ∀ g, g ≠ 0 → (N : ℤ) ∣ aux_sym_9748 (w g) := fun g hg => Int.natAbs_dvd.2 (hdvd g hg)
  obtain ⟨t, aux_sym_9449, h_step_10498⟩ : (N : ℤ) ∈ H := (mem _).2 (Int.dvd_natAbs.2 dvd_rfl)
  set w' := valuationDef_5 w N hN hlg h_step_37899 with h_step_43584
  have aux_sym_1338 : ∀ g, aux_sym_9748 (w' g) = aux_sym_9748 (w g) / N := eq_of_valuation_lem_41 w N hN hlg h_step_37899
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have aux_sym_7039 : aux_sym_9762 ℂ w' := by
    refine ⟨eq_zero_of_valuation_lem_38 w N hN hlg h_step_37899, fun c => ?_⟩
    rw [aux_sym_1338, hwa, hj, aux_sym_6589.2, Int.zero_ediv]
  have h1 : ∃ t, aux_sym_9748 (w' t) = 1 := ⟨t, by rw [aux_sym_1338, h_step_10498, Int.ediv_self hN']⟩
  have hk' : aux_sym_4 w' u = w' (u k) := by
    refine le_antisymm (Finset.sup_le fun m _ => ?_)
      (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
    have hm : w (u m) ≤ w (u k) := hk ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m)
    rw [aux_iff_lem_652 (hw0 _ (hu m)) (hw0 _ (hu k)) (hlg _) (hlg _)] at hm
    have hm' : aux_sym_9748 (w (u k)) / N ≤ aux_sym_9748 (w (u m)) / N := Int.ediv_le_ediv (by omega) hm
    rw [eq_of_valuation_lem_269 w N hN hlg h_step_37899 (hu m),
      eq_of_valuation_lem_269 w N hN hlg h_step_37899 (hu k),
      aux_iff_lem_680]
    omega
  have key : aux_sym_61 w u i = N * aux_sym_61 w' u i := by
    rw [h_step_53778, h_step_53778, hk, hk', aux_sym_1338, aux_sym_1338, mul_sub, Int.mul_ediv_cancel' (h_step_37899 _ (hu i)),
      Int.mul_ediv_cancel' (h_step_37899 _ (hu k))]
  rw [key]
  rcases hat w' aux_sym_7039 h1 i with h | h
  · left; rw [h, mul_zero]
  · right
    have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith

theorem valuation_lt_of_ring_hom_complex_lem {L K F : Type} [Field L] [Algebra ℂ L] [Field K] [Field F] [Algebra K F]
    (hC : AuxNs699 ℂ L) (j : L →+* F)
    (h_step_31441 : ∀ O ∈ aux_decl_252 ℂ L, ∃ v : Valuation F Γ, aux_sym_9762 K v ∧ ∀ g, v (j g) ≤ 1 ↔ g ∈ O) :
    ∃ v : Valuation F Γ, aux_sym_9762 K v ∧ ∃ g, 1 < v g := by
  obtain ⟨O, hO⟩ := aux_sym_9495 hC
  obtain ⟨v, aux_sym_6589, h_step_43541⟩ := h_step_31441 O hO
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
  exact ⟨v, aux_sym_6589, j g, lt_of_not_ge fun h => hg ((h_step_43541 g).1 h)⟩

theorem aux_eq_lem_5029 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold aux_sym_9748
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = _
  ring

theorem aux_ne_zero_lem_218 {a : Γ} (h1 : 1 < a) (hl : aux_sym_6360 a = 0) : aux_sym_9748 a ≠ 0 := by
  intro h0
  have ha : a ≠ 0 := (zero_lt_one.trans h1).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  unfold aux_sym_9748 at h0
  unfold aux_sym_6360 at hl
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 hl
  have hx : x = 1 := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by simpa using h0)
  rw [hx, WithZero.coe_one] at h1
  exact lt_irrefl _ h1

theorem eq_of_valuation_lem_229 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : aux_sym_61 w (fun k => u k / u 0) i = aux_sym_61 w u i := by
  have hc : w (u 0)⁻¹ ≠ 0 := (map_ne_zero w).2 (inv_ne_zero (hu 0))
  have hn : aux_sym_4 w u ≠ 0 := ((zero_lt_iff.2 ((map_ne_zero w).2 (hu 0))).trans_le
    (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0))).ne'
  have e1 : aux_sym_4 w (fun k => u k / u 0) = aux_sym_4 w u * w (u 0)⁻¹ := by
    unfold aux_sym_4
    simp only [div_eq_mul_inv, map_mul]
    exact (Finset.apply_sup_eq_sup_comp (· * w (u 0)⁻¹)
      (fun x y => Monotone.map_sup (f := (· * w (u 0)⁻¹)) (fun _ _ h => by dsimp only; gcongr) x y)
      (by simp)).symm
  unfold aux_sym_61
  rw [e1]
  simp only [div_eq_mul_inv, map_mul]
  rw [aux_eq_lem_5029 ((map_ne_zero w).2 (hu i)) hc, aux_eq_lem_5029 hn hc]
  ring

theorem ring_hom_alg_hom_le_of_valuation_lem (h_step_31245 : aux_sym_280) {K F : Type} [Field K] [Field F] [Algebra K F] (φ : ℂ ≃+* K)
    (D : Derivation K F F) (hF : AuxNs699 K F) (hD : aux_decl_37 D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (h_step_21241 : auxDef_14074 K u fun _ e => e = 0 ∨ e = 8) (v : Valuation F Γ) (aux_sym_6589 : aux_sym_9762 K v)
    (hv1 : ∃ g, 1 < v g) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (j' : F →+* L') (a : Fin 4 → L'),
      AuxNs699 ℂ L' ∧ aux_sym_2928 ℂ L' ≤ 1 ∧ (∀ i, a i ^ 8 = j' (u i / u 0)) ∧
      ∀ c : ℂ, j' (algebraMap K F (φ c)) = algebraMap ℂ L' c := by
  let _ : Algebra ℂ F := ((algebraMap K F).comp φ.toRingHom).toAlgebra
  have hA : ∀ c : ℂ, algebraMap ℂ F c = algebraMap K F (φ c) := fun _ => rfl
  have hA' : ∀ k : K, algebraMap K F k = algebraMap ℂ F (φ.symm k) := fun k => by
    rw [hA, φ.apply_symm_apply]
  have hP : ∀ w : Valuation F Γ, aux_sym_9762 K w → aux_sym_9762 ℂ w := fun w h =>
    ⟨h.1, fun c => by rw [hA]; exact h.2 _⟩
  have hP' : ∀ w : Valuation F Γ, aux_sym_9762 ℂ w → aux_sym_9762 K w := fun w h =>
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
  have h_step_2087 : ∀ x : F, IsAlgebraic K x → IsAlgebraic ℂ x := fun x ⟨p, hp, e⟩ =>
    ⟨p.map φ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.symm.injective).2 hp, by
      have h : (algebraMap ℂ F).comp φ.symm.toRingHom = algebraMap K F :=
        RingHom.ext fun k => (hA' k).symm
      rw [aeval_def, eval₂_map, h]; exact e⟩
  have hC : AuxNs699 ℂ F := by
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
  have h_step_53365 : aux_decl_37 D' :=
    ⟨fun g h => by
      obtain ⟨c, hc⟩ := hD.ker g h
      exact ⟨φ.symm c, hc.trans (hA' c)⟩,
     fun w hw g hg => hD.reg w (hP' w hw) g hg,
     fun g h => by
      obtain ⟨c, hc⟩ := hD.const g fun w hw => h w (hP w hw)
      exact ⟨φ.symm c, hc.trans (hA' c)⟩⟩
  have hu' : ∀ i, u i / u 0 ≠ 0 := fun i => div_ne_zero (hu i) (hu 0)
  have hat : auxDef_14074 ℂ (fun i => u i / u 0) fun _ e => 8 ∣ e := fun w hw ht i => by
    rw [eq_of_valuation_lem_229 w u hu i]
    rcases h_step_21241 w (hP' w hw) ht i with h | h <;> simp [h]
  obtain ⟨g, hg⟩ := hv1
  obtain ⟨L, _, _, j, a, hL, h_step_54951, ha, -⟩ := h_step_31245 ℂ F D' (fun i => u i / u 0) v hC h_step_53365 hu'
    (div_self (hu 0)) hat (hP v aux_sym_6589) ⟨g, aux_ne_zero_lem_218 hg (aux_sym_6589.1 g)⟩
  exact ⟨L, _, _, j.toRingHom, a, hL, h_step_54951, ha, fun c => j.commutes c⟩

theorem of_ring_hom_alg_hom_lem_2 (hL : AuxNs1900.auxDef_10016) {L L' : Type} [Field L] [Algebra ℂ L] [Field L']
    [Algebra ℂ L'] (J : L →+* L') (aux_sym_5952 : ∀ c : ℂ, J (algebraMap ℂ L c) = algebraMap ℂ L' c)
    (hC : AuxNs699 ℂ L') (hg : aux_sym_2928 ℂ L' ≤ 1) (u : Fin 4 → L) (hsum : ∑ i, u i = 0)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (aux_sym_6778 : ∃ i j, Transcendental ℂ (u i / u j)) (a : Fin 4 → L') (ha : ∀ i, a i ^ 8 = J (u i / u 0)) :
    AuxNs1900.auxDef_8992 fun i => J (u i / u 0) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by norm_num : 0 < 8)
  have h_step_18011 : (algebraMap ℂ L' ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have h0 : J (u 0 / u 0) = 1 := by rw [div_self (aux_sym_8036 0), map_one]
  have h_step_12413 : ∑ i, J (u i / u 0) = 0 := by
    rw [← map_sum, ← Finset.sum_div, hsum, zero_div, map_zero]
  have h_step_8076 : AuxNs1900.aux_sym_10853 ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
      fun i => J (u i / u 0) := by
    funext i
    fin_cases i <;> simp [AuxNs1900.aux_sym_10853, mul_pow, h_step_18011, ha, -map_div₀]
  have h_step_16059 : ∀ i, i ≠ 0 → J (u i / u 0) ≠ -1 := by
    intro i hi h
    apply hoff 0 i (Ne.symm hi)
    have e : J ((u 0 + u i) / u 0) = 0 := by rw [add_div, map_add, h, h0, add_neg_cancel]
    exact (div_eq_zero_iff.1 ((map_eq_zero J).1 e)).resolve_right (aux_sym_8036 0)
  have key := hL L' ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] hC hg ?_ ?_
  · rcases key with h | h | h | h
    · exfalso
      refine h_step_16059 1 (by decide) ?_
      simp [mul_pow, h_step_18011, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_step_16059 2 (by decide) ?_
      simp [mul_pow, h_step_18011, ha, h0, -map_div₀] at h
      linear_combination h
    · exfalso
      refine h_step_16059 3 (by decide) ?_
      simp [ha, h0, -map_div₀] at h
      linear_combination h
    · rwa [h_step_8076] at h
  · simp [mul_pow, h_step_18011, ha, h0, -map_div₀]
    rw [Fin.sum_univ_four, h0] at h_step_12413
    linear_combination h_step_12413
  · rintro ⟨g, c, hc⟩
    obtain ⟨i, j, hij⟩ := aux_sym_6778
    have aux_sym_6589 : ![a 0, algebraMap ℂ L' ζ * a 1, algebraMap ℂ L' ζ * a 2, a 3] =
        fun i => algebraMap ℂ L' (c i) * g := funext hc
    have hw : ∀ i, J (u i / u 0) = algebraMap ℂ L' (AuxNs1900.aux_sym_10853 c i) * g ^ 8 := by
      intro i
      rw [← congrFun h_step_8076 i, aux_sym_6589]
      fin_cases i <;> simp [AuxNs1900.aux_sym_10853, mul_pow]
    have hc0 : algebraMap ℂ L' (AuxNs1900.aux_sym_10853 c 0) * g ^ 8 = 1 := by rw [← hw 0, h0]
    have aux_sym_1930 : algebraMap ℂ L' (AuxNs1900.aux_sym_10853 c 0) ≠ 0 := left_ne_zero_of_mul_eq_one hc0
    have hk : ∀ i, u i / u 0 = algebraMap ℂ L (AuxNs1900.aux_sym_10853 c i / AuxNs1900.aux_sym_10853 c 0) := by
      intro i
      apply J.injective
      rw [aux_sym_5952, hw i, map_div₀, eq_div_iff aux_sym_1930]
      linear_combination (algebraMap ℂ L' (AuxNs1900.aux_sym_10853 c i)) * hc0
    apply hij
    rw [← div_div_div_cancel_right₀ (aux_sym_8036 0) (u i) (u j), hk i, hk j, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem of_ring_hom_lem_146 {R R' : Type} [Field R] [Field R'] (f : R →+* R') {u : Fin 4 → R}
    (h : AuxNs1900.auxDef_8992 u) : AuxNs1900.auxDef_8992 fun i => f (u i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  refine ⟨σ, f α, f A, f B, f C, f E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_pow, h1, map_ofNat]
  · rw [← map_pow, h2]
  · rw [← map_pow, h3]
  · rw [← map_pow, h4, map_neg]
  · rw [← map_pow, h5, map_neg]
  · simp only [← map_pow, ← map_add, ← map_mul, aux_sym_10106]
  · simp only [← map_pow, ← map_add, ← map_mul, h7]

theorem aux_lem_13184 {R : Type} [Field R] {w u : Fin 4 → R} (β : R)
    (hw : ∀ i, β ^ 8 * w i = u i) (h : AuxNs1900.auxDef_8992 w) : AuxNs1900.auxDef_8992 u := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  refine ⟨σ, α, β * A, β * B, β * C, β * E, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, h2, hw]
  · rw [mul_pow, h3, hw]
  · rw [mul_pow, h4, mul_neg, hw]
  · rw [mul_pow, h5, mul_neg, hw]
  · linear_combination β ^ 2 * aux_sym_10106
  · linear_combination β ^ 2 * h7

theorem alg_hom_lem_140 {L L' : Type} [Field L] [Field L'] [Algebra L L'] (w : Fin 4 → L)
    (h : AuxNs1900.auxDef_8992 fun i => algebraMap L L' (w i)) :
    AuxNs1900.auxDef_8992 fun i => algebraMap L (algebraicClosure L L') (w i) := by
  obtain ⟨σ, α, A, B, C, E, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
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
    apply Subtype.val_injective <;> simp [h1, h2, h3, h4, h5, aux_sym_10106, h7] <;>
    exact (map_ofNat (algebraicClosure L L').val 2).symm

theorem alg_hom_of_ring_hom_lem_4 {L L' : Type} [Field L] [Field L'] (J : L →+* L') (u : Fin 4 → L)
    (hu : u 0 ≠ 0) (h : AuxNs1900.auxDef_8992 fun i => J (u i / u 0)) :
    AuxNs1900.auxDef_8992 fun i => algebraMap L (AlgebraicClosure L) (u i) := by
  let _ := J.toAlgebra
  have h' : AuxNs1900.auxDef_8992 fun i => algebraMap L L' (u i / u 0) := h
  have hM := alg_hom_lem_140 _ h'
  let φ : algebraicClosure L L' →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have h2 := of_ring_hom_lem_146 φ.toRingHom hM
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] at h2
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L (AlgebraicClosure L) (u 0))
    (n := 8) (by norm_num)
  refine aux_lem_13184 β (fun i => ?_) h2
  rw [hβ, ← map_mul, mul_div_cancel₀ _ hu]

end aux_sym_6425

theorem aux_lem_15286 : auxDef_336 := by
  intro hG hDf hA hE h_step_31245 hL L _ _ u hC hg hsum aux_sym_8036 hoff aux_sym_6778 hat
  rcases hG ℂ L hC hg (aux_sym_6425.aux_sym_9495 hC) with ⟨t, ht⟩ | ⟨f, t, y, f1, f2, aux_sym_2616⟩
  · obtain ⟨i, k, hik⟩ := aux_sym_6778
    have tt := aux_sym_6425.complex_lem_320 t _ ht hik
    obtain ⟨g, P, hg0, h0, hcop, h_step_12339⟩ := aux_sym_6425.poly_complex_ne_zero_lem_8 t ht tt u aux_sym_8036
    obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ := aux_sym_6425.poly_complex_ne_zero_of_valuation_lem t tt u hsum hoff ⟨i, k, hik⟩ hat g P hg0
      h0 hcop h_step_12339 (aux_sym_6425.valuation_poly_ne_zero_lem_2 t ht tt) (aux_sym_6425.valuation_poly_ne_zero_lem t ht tt)
    exact (aux_sym_6425.of_poly_complex_lem_8 hDf P h0 s1 s2 hcop aux_sym_7098 aux_sym_9858 aux_sym_4813).elim
  · obtain ⟨φ⟩ := aux_sym_6425.aux_lem_27267
    obtain ⟨F, _, _, D, j, -, -, q, hj, -, -, h_step_31441⟩ := hA 2 ℂ L φ.toRingHom f t y (by norm_num) f1 f2 aux_sym_2616
    obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q rfl
    have h_step_41739 := aux_sym_6425.eq_zero_of_ring_hom_alg_hom_lem j φ.toRingHom hj u aux_sym_8036 hat
    have inj := j.injective
    have aux_sym_3958 : aux_sym_6426.aux_sym_9970 D (fun i => j (u i)) := by
      refine ⟨?_, fun i => (map_ne_zero j).2 (aux_sym_8036 i), fun i k hik => ?_, ?_⟩
      · rw [← map_sum, hsum, map_zero]
      · rw [← map_add]; exact (map_ne_zero j).2 (hoff i k hik)
      · obtain ⟨i, k, hik⟩ := aux_sym_6778
        refine ⟨i, k, fun h0 => hik ?_⟩
        obtain ⟨c, hc⟩ := aux_sym_1323.ker _ h0
        rw [← map_div₀] at hc
        have e1 : u i / u k = algebraMap ℂ L (φ.symm c) := inj (by rw [hc, hj]; simp)
        rw [e1]; exact isAlgebraic_algebraMap _
    have h_step_21241 := hE (PadicAlgCl 2) F D (fun i => j (u i)) aux_sym_3958 aux_sym_1323 aux_sym_1492 aux_sym_4257 h_step_41739
    obtain ⟨v, aux_sym_6589, hv1⟩ := aux_sym_6425.valuation_lt_of_ring_hom_complex_lem hC j h_step_31441
    obtain ⟨L', _, _, j', a, hC', hg', ha, hj'⟩ := aux_sym_6425.ring_hom_alg_hom_le_of_valuation_lem h_step_31245 φ D aux_sym_1492 aux_sym_1323
      (fun i => j (u i)) (fun i => (map_ne_zero j).2 (aux_sym_8036 i)) h_step_21241 v aux_sym_6589 hv1
    have aux_sym_5952 : ∀ c : ℂ, (j'.comp j) (algebraMap ℂ L c) = algebraMap ℂ L' c := fun c => by
      rw [RingHom.comp_apply, hj]; exact hj' c
    have h_step_23016 := aux_sym_6425.of_ring_hom_alg_hom_lem_2 hL (j'.comp j) aux_sym_5952 hC' hg' u hsum aux_sym_8036 hoff aux_sym_6778 a
      (fun i => by simp only [ha, RingHom.comp_apply, map_div₀])
    exact aux_sym_6425.alg_hom_of_ring_hom_lem_4 (j'.comp j) u (aux_sym_8036 0) h_step_23016

end aux_sym_5167.AuxNs1603
