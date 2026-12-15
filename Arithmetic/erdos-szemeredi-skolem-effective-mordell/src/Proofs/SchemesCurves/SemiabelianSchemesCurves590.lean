import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace SchemesCurvesNs162

instance h_step_hyp_20448 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : ArtinGaloisStruct584 R) [IsCommMonObj G.X] : IsCommMonObj (injDef e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma schemes_curves_prop_lem_590 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : ArtinGaloisStruct584 R) (h : IsSchemeEqPred G.X) : IsSchemeEqPred (injDef e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma abs_eq_lem_434 (bp : CombinatoricsGraphNs176) {R : Type} [CommRing R] (G : ArtinGaloisStruct584 R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : MatrixLinearNs902 (injDef e G) n)
    (Ω : Type) [Field Ω] (h_eq_hyp_6376 : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = h_eq_hyp_6376) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom h_eq_hyp_6376)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma prime_spectrum_abs_mem_lem (bp : CombinatoricsGraphNs176) (pt : SchemesCurvesStruct150) (scheme_eq_lem_284 : SchemesCurvesStruct54) {K : Type} [Field K]
    [NumberField K] (G : ArtinGaloisStruct584 (𝓞 K)) [IsCommMonObj G.X] (hG : IsSchemeEqPred G.X)
    (h_step_hyp_26934 : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      HasSemiabelianComponent (injDef e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine abs_eq_lem_434 bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (schemes_curves_prop_lem_590 _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine abs_eq_lem_434 bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact scheme_eq_lem_284 _ _ n (schemes_curves_prop_lem_590 _ G hG) (h_step_hyp_26934 _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end SchemesCurvesNs162

open SchemesCurvesNs162 in
theorem SchemesCurvesNs162 : IsSchemesCurvesEqPred12 := by
  intro bp pt scheme_eq_lem_284 lc qp K _ _ A 𝒩 ⟨law, h_step_hyp_28838, h_step_hyp_26934⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) h_step_hyp_28838
  have hft : IsSchemeEqPred (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.quasiCompact
    exact ⟨inferInstanceAs (LocallyOfFiniteType 𝒩.hom), inferInstanceAs (QuasiCompact 𝒩.hom)⟩
  refine ⟨?_, fun n hn => ⟨(𝟙 (Over.mk 𝒩.hom) ^ n).left, ?_, Over.w _, hgen n⟩⟩
  · have h : (η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom = 𝟙 _ := Over.w η[Over.mk 𝒩.hom]
    have : AlgebraicGeometry.Surjective ((η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom) := by
      rw [h]; infer_instance
    exact AlgebraicGeometry.Surjective.of_comp (η[Over.mk 𝒩.hom]).left 𝒩.hom
  · set f := 𝟙 (Over.mk 𝒩.hom) ^ n
    have hfl : f.left ≫ 𝒩.hom = 𝒩.hom := Over.w f
    refine qp _ _ f.left ?_ ?_
    · have : LocallyOfFiniteType (f.left ≫ 𝒩.hom) := by rw [hfl]; exact hft.1
      exact locallyOfFiniteType_of_comp f.left 𝒩.hom
    intro Ω _ Q
    have hT := prime_spectrum_abs_mem_lem bp pt scheme_eq_lem_284 (Grp.mk (Over.mk 𝒩.hom)) hft h_step_hyp_26934 n hn Ω (Q ≫ 𝒩.hom)
    by_cases coeff_ne_zero_of_val_lem : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := coeff_ne_zero_of_val_lem
    have val_fld_1804 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let mvpoly_poly_eq_zero_lem_82 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (val_fld_1804 P hP)
    have deriv_coeff_nat_deg_le_lem_6 : ∀ P hP, mvpoly_poly_eq_zero_lem_82 P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc mvpoly_poly_eq_zero_lem_82 P hP ^ n = (mvpoly_poly_eq_zero_lem_82 P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = mvpoly_poly_eq_zero_lem_82 P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [mvpoly_poly_eq_zero_lem_82] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨mvpoly_poly_eq_zero_lem_82 P.1 P.2 / mvpoly_poly_eq_zero_lem_82 P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, deriv_coeff_nat_deg_le_lem_6 P.1 P.2, deriv_coeff_nat_deg_le_lem_6 P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * mvpoly_poly_eq_zero_lem_82 P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end Arithmetic2.AbelianHeights.Semiabelian
