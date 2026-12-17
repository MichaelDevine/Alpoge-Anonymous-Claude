import Proofs.NumberField.NumberFieldPlaceLaurent

open Polynomial NumberField Filter

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1717

private lemma aux_lem_32746 {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    [IsReduced S] {x : S} (hx : IsIntegral F x) : Squarefree (minpoly F x) := by
  intro Q hQ
  obtain ⟨Q', hQ'⟩ := hQ
  have h0 : minpoly F x ≠ 0 := minpoly.ne_zero hx
  have aux_sym_6647 : aeval x (Q * Q') = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2, ?_⟩
    have hsq : (Q * Q') ^ 2 = minpoly F x * Q' := by rw [hQ']; ring
    rw [← map_pow, hsq, map_mul, minpoly.aeval, zero_mul]
  have aux_sym_8036 : Q * Q' ≠ 0 := by
    rintro h
    apply h0
    rw [hQ', mul_assoc, h, mul_zero]
  have hdvd : Q * (Q * Q') ∣ 1 * (Q * Q') := by
    rw [one_mul, ← mul_assoc, ← hQ']
    exact minpoly.dvd F x aux_sym_6647
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right aux_sym_8036).1 hdvd)

private lemma poly_aeval_eq_zero_lem_8 {F S : Type*} [Field F] [CharZero F]
    [CommRing S] [Algebra F S] [IsReduced S] [Module.Finite F S] (x : S) :
    ∃ P U V : F[X], P.Monic ∧ aeval x P = 0 ∧ U * P + V * derivative P = 1 := by
  have hx : IsIntegral F x := .of_finite F x
  obtain ⟨U, V, h⟩ : (minpoly F x).Separable :=
    PerfectField.separable_iff_squarefree.2 (aux_lem_32746 hx)
  exact ⟨minpoly F x, U, V, minpoly.monic hx, minpoly.aeval F x, h⟩

private lemma place_eventually_le_of_number_field_lem {F : Type*} [Field F] [NumberField F] (c : F) :
    ∀ᶠ w : FinitePlace F in cofinite, w c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Eventually.of_forall fun w => by simp
  · rw [eventually_cofinite]
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h
    exact hw h.le

private lemma ideal_comap_eq_zero_of_poly_lem {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (O : Subring F) (B : Subalgebra O R) (I : Ideal R) (p : F[X]) (hp : (p.coeffs : Set F) ⊆ O)
    (b : B) (h : aeval (Ideal.Quotient.mk I (b : R)) p = 0) :
    aeval (Ideal.Quotient.mkₐ O (I.comap B.val) b) (p.toSubring O hp) = 0 := by
  rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    ← aeval_algHom_apply, ← Ideal.Quotient.eq_zero_iff_mem, ← aeval_map_algebraMap F,
    show Polynomial.map (algebraMap O F) _ = p from map_toSubring p O hp, ← Ideal.Quotient.mkₐ_eq_mk F, ← aeval_algHom_apply]
  exact h

theorem aux_lem_6589 : numberFieldPlaceIdealDef := by
  intro F R _ _ _ _ T I hI hfin
  classical
  have : IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
  choose P U V h_step_16576 aux_sym_5102 h_step_20222 using fun t : R =>
    poly_aeval_eq_zero_lem_8 (F := F) (Ideal.Quotient.mk I t)
  have aux_sym_398 : ∀ᶠ w : FinitePlace F in cofinite, ∀ t ∈ T,
      ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, w c ≤ 1 := by
    rw [eventually_all_finset]
    intro t _
    rw [eventually_all_finset]
    intro c _
    exact place_eventually_le_of_number_field_lem c
  filter_upwards [aux_sym_398] with w hw O B hO hB
  subst hB
  set J := I.comap (Algebra.adjoin O (T : Set R)).val
  set f := Ideal.Quotient.mkₐ O J
  set s : Set (Algebra.adjoin O (T : Set R)) := Subtype.val ⁻¹' (T : Set R)
  have h_step_28780 : ∀ t ∈ T, ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, c ∈ O :=
    fun t ht c hc => (hO c).2 (hw t ht c hc)
  have hgen : ∀ b ∈ s, ∃ p q : O[X], p.Monic ∧ aeval (f b) p = 0 ∧
      aeval (f b) q * aeval (f b) (derivative p) = 1 := by
    intro b hb
    have hb' : (b : R) ∈ T := hb
    have hP : ((P b).coeffs : Set F) ⊆ O := fun c hc => h_step_28780 b hb' c (by simp_all)
    have hU : ((U b).coeffs : Set F) ⊆ O := fun c hc => h_step_28780 b hb' c (by simp_all)
    have hV : ((V b).coeffs : Set F) ⊆ O := fun c hc => h_step_28780 b hb' c (by simp_all)
    have hrel : (U b).toSubring O hU * (P b).toSubring O hP +
        (V b).toSubring O hV * derivative ((P b).toSubring O hP) = 1 := by
      apply Polynomial.map_injective O.subtype Subtype.val_injective
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map,
        map_toSubring]
      exact h_step_20222 b
    have h_step_47028 := ideal_comap_eq_zero_of_poly_lem O _ I (P b) hP b (aux_sym_5102 b)
    refine ⟨(P b).toSubring O hP, (V b).toSubring O hV, (monic_toSubring _ _ _).2 (h_step_16576 b),
      h_step_47028, ?_⟩
    have := congrArg (aeval (f b)) hrel
    rwa [map_add, map_mul, map_mul, h_step_47028, mul_zero, zero_add, map_one] at this
  have hfinite : (f '' s).Finite :=
    ((T.finite_toSet).preimage Subtype.val_injective.injOn).image f
  have htop : Algebra.adjoin O (f '' s) = ⊤ := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_adjoin_coe_preimage, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective O J
  constructor
  · rw [Module.finite_def, ← Algebra.top_toSubmodule, ← htop]
    refine fg_adjoin_of_finite hfinite ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨p, -, hp, aux_sym_5102, -⟩ := hgen b hb
    exact ⟨p, hp, by rwa [← aeval_def]⟩
  · rw [Algebra.formallyUnramified_iff]
    have hD : KaehlerDifferential.D O (Algebra.adjoin O (T : Set R) ⧸ J) = 0 := by
      refine Derivation.ext_of_adjoin_eq_top _ htop ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, q, -, aux_sym_5102, hunit⟩ := hgen b hb
      have h := (KaehlerDifferential.D O _).map_aeval p (f b)
      rw [aux_sym_5102, map_zero] at h
      show KaehlerDifferential.D O _ (f b) = 0
      rw [← one_smul (Algebra.adjoin O (T : Set R) ⧸ J) (KaehlerDifferential.D O _ (f b)), ← hunit, mul_smul, ← h, smul_zero]
    have h_step_26873 := KaehlerDifferential.span_range_derivation O (Algebra.adjoin O (T : Set R) ⧸ J)
    rw [hD] at h_step_26873
    simp at h_step_26873
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := h_step_26873 ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := h_step_26873 ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1717
