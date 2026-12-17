import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs1287

instance h_step_18095 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : schemeDef_252 R) [IsCommMonObj G.X] : IsCommMonObj (aux_sym_125 e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma of_ring_hom_lem_85 {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : schemeDef_252 R) (h : schemeDef_28 G.X) : schemeDef_28 (aux_sym_125 e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma scheme_eq_of_ring_hom_lem_4 (bp : AuxNs1289) {R : Type} [CommRing R] (G : schemeDef_252 R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : AuxNs2284 (aux_sym_125 e G) n)
    (Ω : Type) [Field Ω] (h_step_36782 : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = h_step_36782) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom h_step_36782)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma aux_sym_1031 (bp : AuxNs1289) (pt : auxDef_7421) (aux_sym_8806 : auxDef_2700) {K : Type} [Field K]
    [NumberField K] (G : schemeDef_252 (𝓞 K)) [IsCommMonObj G.X] (hG : schemeDef_28 G.X)
    (h_step_23817 : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      schemeDef_65 (aux_sym_125 e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine scheme_eq_of_ring_hom_lem_4 bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (of_ring_hom_lem_85 _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine scheme_eq_of_ring_hom_lem_4 bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact aux_sym_8806 _ _ n (of_ring_hom_lem_85 _ G hG) (h_step_23817 _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end AuxNs1287

open AuxNs1287 in
theorem AuxNs1287 : auxDef_516 := by
  intro bp pt aux_sym_8806 lc qp K _ _ A 𝒩 ⟨law, h_step_25479, h_step_23817⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) h_step_25479
  have hft : schemeDef_28 (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.fld_16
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
    have hT := aux_sym_1031 bp pt aux_sym_8806 (Grp.mk (Over.mk 𝒩.hom)) hft h_step_23817 n hn Ω (Q ≫ 𝒩.hom)
    by_cases aux_sym_8036 : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp aux_sym_8036]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := aux_sym_8036
    have aux_sym_3171 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let aux_sym_2431 : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (aux_sym_3171 P hP)
    have aux_sym_5406 : ∀ P hP, aux_sym_2431 P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc aux_sym_2431 P hP ^ n = (aux_sym_2431 P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = aux_sym_2431 P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [aux_sym_2431] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨aux_sym_2431 P.1 P.2 / aux_sym_2431 P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, aux_sym_5406 P.1 P.2, aux_sym_5406 P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * aux_sym_2431 P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end aux_sym_5167.aux_sym_6953.aux_sym_8254
