import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false

namespace PureShimura.MatrixLinearNs2048

theorem schemes_curves_prop_of_inj_lem_2 {A R K : Type} [CommRing A] [CommRing R] [Algebra A R] [Field K] [Algebra A K]
    (h : Function.Injective (algebraMap A K)) [Module.Flat A R] [IsReduced (TensorProduct A K R)] :
    IsReduced R := by
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[A] TensorProduct A K R) := by
    have h1 : Function.Injective ((Algebra.linearMap A K).rTensor R) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ h
    have h2 : ∀ x : R, (Algebra.TensorProduct.includeRight : R →ₐ[A] TensorProduct A K R) x =
        (Algebra.linearMap A K).rTensor R ((TensorProduct.lid A R).symm x) := by
      intro x; simp [Algebra.TensorProduct.includeRight_apply]
    intro x y hxy
    rw [h2, h2] at hxy
    exact (TensorProduct.lid A R).symm.injective (h1 hxy)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : R →ₐ[A] TensorProduct A K R) hi

theorem schemes_curves_prop_lem_1524 {P S : Type} [CommRing P] [IsDomain P] [IsNoetherianRing P] [CommRing S] [Algebra P S]
    [Algebra.Etale P S] : IsReduced S := by
  haveI : Module.Flat P S := Algebra.Smooth.flat_of_isNoetherianRing P S
  haveI : IsReduced (TensorProduct P (FractionRing P) S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing P) _
  exact schemes_curves_prop_of_inj_lem_2 (K := FractionRing P) (IsFractionRing.injective P (FractionRing P))

theorem schemes_curves_prop_of_ideal_lem_296 {R : Type} [CommRing R] (s : Set R) (hs : Ideal.span s = ⊤)
    (h : ∀ x ∈ s, IsReduced (Localization.Away x)) : IsReduced R := by
  refine ⟨fun r hr => ?_⟩
  let I : Ideal R := (Submodule.span R {r}).annihilator
  have hsub : s ⊆ I.radical := by
    intro x hxs
    haveI := h x hxs
    have h0 : algebraMap R (Localization.Away x) r = 0 := (hr.map _).eq_zero
    obtain ⟨⟨m, hm⟩, h_le_hyp_10594⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ r).1 h0
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, (Submodule.mem_annihilator_span_singleton _ _).2 (by simpa [smul_eq_mul] using h_le_hyp_10594)⟩
  have htop : I.radical = ⊤ := eq_top_iff.2 (hs ▸ Ideal.span_le.2 hsub)
  rw [Ideal.radical_eq_top] at htop
  have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
  simpa using (Submodule.mem_annihilator_span_singleton _ _).1 h1

theorem schemes_curves_eq_lem_2376 {K S : Type} [Field K] [CommRing S] [Algebra K S] [Algebra.Smooth K S] : IsReduced S := by
  obtain ⟨s, hs, hx⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth K S
  refine schemes_curves_prop_of_ideal_lem_296 s hs fun x hxs => ?_
  haveI := hx x hxs
  have hf : (algebraMap K (Localization.Away x)).IsStandardSmooth := by
    rwa [RingHom.isStandardSmooth_algebraMap]
  obtain ⟨n, g, -, hg⟩ := hf.exists_etale_mvPolynomial
  letI := g.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away x) := hg
  exact schemes_curves_prop_lem_1524 (P := MvPolynomial (Fin n) K)

theorem schemes_curves_prop_lem_248 {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [Algebra.Smooth A R] :
    Module.Flat A R := by
  obtain ⟨A₀, B₀, _, _, hfg, polynomial_rings_eq_of_mvpoly_poly_lem_560, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A R
  haveI : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType A₀).1 hfg
  haveI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  haveI : Module.Flat A₀ B₀ := Algebra.Smooth.flat_of_isNoetherianRing A₀ B₀
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

theorem schemes_curves_eq_lem_2516 : IsComplexAnalyticExistsPred74 := by
  intro A R _ _ _ _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  haveI := schemes_curves_prop_lem_248 (A := A) (R := R)
  haveI : IsReduced (TensorProduct A (FractionRing A) R) := schemes_curves_eq_lem_2376 (K := FractionRing A)
  exact schemes_curves_prop_of_inj_lem_2 (K := FractionRing A) (IsFractionRing.injective A (FractionRing A))

end PureShimura.MatrixLinearNs2048
