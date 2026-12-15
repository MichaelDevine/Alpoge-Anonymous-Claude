import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace SchemesCurvesNs118

open IsLocalRing

theorem schemes_curves_exists_of_ideal_lem_30 {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (π : R)
    (hm : maximalIdeal R = Ideal.span {π}) (x : R) (hx : x ≠ 0) :
    ∃ (u : R) (n : ℕ), IsUnit u ∧ x = u * π ^ n := by
  have hbot :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top
  have hex : ∃ n, x ∉ maximalIdeal R ^ n := by
    by_contra h
    push Not at h
    apply hx
    have : x ∈ ⨅ i : ℕ, maximalIdeal R ^ i := Ideal.mem_iInf.mpr h
    rw [hbot] at this
    simpa using this
  classical
  let N := Nat.find hex
  have hN : x ∉ maximalIdeal R ^ N := Nat.find_spec hex
  have val_fld_4070 : N ≠ 0 := by
    intro h0
    apply hN
    rw [h0, pow_zero, Ideal.one_eq_top]
    trivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero val_fld_4070
  have hxn : x ∈ maximalIdeal R ^ n := by
    have := Nat.find_min hex (show n < N by omega)
    simpa using this
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hxn
  obtain ⟨a, rfl⟩ := hxn
  refine ⟨a, n, ?_, rfl⟩
  by_contra ha
  apply hN
  have ha' : a ∈ maximalIdeal R := (mem_maximalIdeal a).mpr (mem_nonunits_iff.mpr ha)
  rw [hm, Ideal.mem_span_singleton'] at ha'
  obtain ⟨b, rfl⟩ := ha'
  rw [hn, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨b, by rw [pow_succ]; ring⟩

theorem schemes_curves_prop_of_ideal_lem_272 {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (π : R) (hm : maximalIdeal R = Ideal.span {π})
    (hπ : π = 0 ∨ IsSMulRegular R π) : IsDomain R := by
  rcases hπ with h0 | hreg
  · have : IsField R := by
      rw [isField_iff_maximalIdeal_eq, hm, h0, Set.singleton_zero, Ideal.span_zero]
    exact this.isDomain
  · refine @NoZeroDivisors.to_isDomain R _ _ ⟨fun {x y} hxy => ?_⟩
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨u, n, hu, rfl⟩ := schemes_curves_exists_of_ideal_lem_30 π hm x coeff_ne_zero_of_val_lem.1
    obtain ⟨v, l, core_arithmetic_eq_lem_15176, rfl⟩ := schemes_curves_exists_of_ideal_lem_30 π hm y coeff_ne_zero_of_val_lem.2
    have h1 : (u * v) * π ^ (n + l) = 0 := by rw [← hxy]; ring
    have h2 : π ^ (n + l) = 0 := (hu.mul core_arithmetic_eq_lem_15176).mul_right_eq_zero.mp h1
    have h_step_hyp_34394 : IsSMulRegular R (π ^ (n + l)) := hreg.pow _
    have : (1 : R) = 0 := h_step_hyp_34394 (by simp [smul_eq_mul, h2])
    exact one_ne_zero this

theorem mvpoly_poly_ideal_prop_lem_16 (k : Type) [Field k] :
    IsPrincipalIdealRing (MvPolynomial (Fin 1) k) :=
  IsPrincipalIdealRing.of_surjective
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.toRingEquiv.toRingHom
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm.surjective

end SchemesCurvesNs118

theorem SchemesCurvesNs118 : IsCoreArithmeticEqPred286 := by
  intro _ k B _ _ _ hB p _
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k B
  let A := MvPolynomial (Fin 1) k
  let _ : Algebra A B := g.toRingHom.toAlgebra
  have : Algebra.Etale A B := hg
  have := SchemesCurvesNs118.mvpoly_poly_ideal_prop_lem_16 k
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let R := Localization.AtPrime p
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  let q : Ideal A := p.under A
  let _ := Localization.AtPrime.algebraOfLiesOver q p
  have mvpoly_poly_coeff_eq_lem_106 : q.map (algebraMap A R) = IsLocalRing.maximalIdeal R :=
    ((Algebra.isUnramifiedAt_iff_map_eq A q p).mp inferInstance).2
  obtain ⟨t, ht⟩ := (IsPrincipalIdealRing.principal q : q.IsPrincipal)
  have hm : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R t} := by
    rw [← mvpoly_poly_coeff_eq_lem_106, ht, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  refine SchemesCurvesNs118.schemes_curves_prop_of_ideal_lem_272 _ hm ?_
  by_cases matrix_linear_exists_lem_1318 : t = 0
  · left
    simp [matrix_linear_exists_lem_1318]
  · right
    have : Module.Flat A R := Module.Flat.trans A B R
    have reg : IsSMulRegular A t := fun a b hab => mul_left_cancel₀ matrix_linear_exists_lem_1318 hab
    exact reg.of_flat

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
