import Mathlib
import Reductions.Scheme.SchemeComapEq3
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

private theorem scheme_sheaf_eq_lem_18 {Y : Scheme.{u}} (Z : Closeds ↥Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem scheme_sheaf_lem_9 {Y T : Scheme.{u}} (g : T ⟶ Y)
    [IsOpenImmersion g] (Z : Closeds ↥Y) (W : Closeds ↥T)
    (hW : (W : Set ↥T) = g.base ⁻¹' (Z : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g
      = Scheme.IdealSheafData.vanishingIdeal W := by
  have h_step_3470 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap g := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support = W := by
    rw [Scheme.IdealSheafData.support_comap, scheme_sheaf_eq_lem_18]
    exact TopologicalSpace.Closeds.ext hW.symm
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, h_step_3470]

private theorem of_local_ring_ring_hom_lem_7 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : idealLocalRingDef R n x) :
    idealLocalRingDef S n (fun i => e (x i)) := by
  unfold idealLocalRingDef at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have hmax : Ideal.comap (e : R →+* S) (IsLocalRing.maximalIdeal S)
        = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (e : R →+* S) e.surjective)
    have hm : Ideal.map (e : R →+* S) (IsLocalRing.maximalIdeal R)
        = IsLocalRing.maximalIdeal S := by
      rw [← hmax]
      exact Ideal.map_comap_of_surjective (e : R →+* S) e.surjective _
    have h_step_5657 : Ideal.span (Set.range fun i => e (x i))
        = Ideal.map (e : R →+* S) (Ideal.span (Set.range x)) := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h_step_5657, h1, hm]
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem of_local_ring_ring_hom_lem_3 {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R) (y : Fin n → S)
    (hxy : ∀ i, e (x i) = y i) (h : idealLocalRingDef R n x) :
    idealLocalRingDef S n y := by
  have hy : y = fun i => e (x i) := (funext fun i => hxy i).symm
  subst hy
  exact of_local_ring_ring_hom_lem_7 e n x h

private theorem aux_surjective_lem_17 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨(CommRingCat.Hom.hom e.hom) a, ?_⟩
  simp

private theorem eq_of_scheme_lem_430 {T : Scheme.{u}} {U V : T.Opens}
    (h : Opposite.op U = Opposite.op V) (z : ↥T) (hz : z ∈ U) (hz' : z ∈ V) :
    T.presheaf.map (eqToHom h) ≫ T.presheaf.germ V z hz' = T.presheaf.germ U z hz := by
  have h' : U = V := congrArg Opposite.unop h
  subst h'
  simp

private theorem scheme_eq_lem_23 {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_step_5611 : g.base z ∈ (g ''ᵁ U : Y.Opens)) :
    (Scheme.Hom.appIso g U).inv ≫ Y.presheaf.germ (g ''ᵁ U) (g.base z) h_step_5611 ≫
        Scheme.Hom.stalkMap g z = T.presheaf.germ U z hz := by
  have h1 : Y.presheaf.germ (g ''ᵁ U) (g.base z) h_step_5611 ≫ Scheme.Hom.stalkMap g z
      = Scheme.Hom.app g (g ''ᵁ U) ≫ T.presheaf.germ (g ⁻¹ᵁ (g ''ᵁ U)) z h_step_5611 :=
    Scheme.Hom.germ_stalkMap g (g ''ᵁ U) z h_step_5611
  rw [h1, ← Category.assoc]
  simp
  exact eq_of_scheme_lem_430 _ z hz h_step_5611

private theorem scheme_eq_lem_55 {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_step_5611 : g.base z ∈ (g ''ᵁ U : Y.Opens))
    (a : Γ(T, U)) :
    (ConcreteCategory.hom (Scheme.Hom.stalkMap g z))
        ((ConcreteCategory.hom (Y.presheaf.germ (g ''ᵁ U) (g.base z) h_step_5611))
          ((ConcreteCategory.hom (Scheme.Hom.appIso g U).inv) a))
      = (ConcreteCategory.hom (T.presheaf.germ U z hz)) a := by
  have h := congrArg (fun m : Γ(T, U) ⟶ T.presheaf.stalk z => (ConcreteCategory.hom m) a)
    (scheme_eq_lem_23 g U z hz h_step_5611)
  simpa only [CommRingCat.comp_apply] using h

theorem aux_eq_lem_5801 (d : AuxNs3964 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.auxDef_2766 i).base ⁻¹'
        (s.auxDef_109.base ⁻¹' ((aux_sym_6247 f : Closeds ↥X) : Set ↥X))
      = (d.seq i).auxDef_109.base ⁻¹'
        ((aux_sym_6247 (d.cover.f i ≫ f) : Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have hcomp := d.aux_eq_lem_3019 i
  have aux_sym_8119 := d.aux_eq_lem_8919 i
  ext x
  simp only [Set.mem_preimage]
  have hx : s.auxDef_109.base ((d.auxDef_2766 i).base x)
      = (d.cover.f i).base ((d.seq i).auxDef_109.base x) := by
    have h := congrArg (fun g : (d.seq i).top ⟶ X => g.base x) hcomp
    simpa using h
  rw [hx, ← Set.mem_preimage, aux_sym_8119]

theorem comap_eq_lem_38 (d : AuxNs3964 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (schemeSheafDef_13 s.auxDef_109 (aux_sym_6247 f)).comap (d.auxDef_2766 i)
      = schemeSheafDef_13 (d.seq i).auxDef_109 (aux_sym_6247 (d.cover.f i ≫ f)) := by
  have h1 := d.aux_eq_lem_5801 i
  unfold schemeSheafDef_13
  exact scheme_sheaf_lem_9 (d.auxDef_2766 i) _ _ h1.symm

private theorem of_scheme_sheaf_lem_281 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (H : ∀ y : ↥Y, ∃ (T : Scheme.{u}) (g : T ⟶ Y) (_ : IsOpenImmersion g) (z : ↥T),
      g.base z = y ∧ AuxNs4531 (I.comap g)) : AuxNs4531 I := by
  intro y
  obtain ⟨T, g, hg, z, hzy, h_step_47062⟩ := H y
  subst hzy
  have := hg
  obtain ⟨hreg, U, h_step_25586, n, F, J, aux_sym_5649, aux_sym_8526⟩ := h_step_47062 z
  have : IsRegularLocalRing ↑(T.presheaf.stalk z) := hreg
  obtain ⟨E, hE⟩ : ∃ E : (↑(Y.presheaf.stalk (g.base z)) : Type u) ≃+* ↑(T.presheaf.stalk z),
      ∀ x, E x = (ConcreteCategory.hom (Scheme.Hom.stalkMap g z)) x :=
    ⟨(asIso (Scheme.Hom.stalkMap g z)).commRingCatIsoToRingEquiv, fun _ => rfl⟩
  have h_step_5611 : g.base z ∈ (g ''ᵁ (U : T.Opens) : Y.Opens) := ⟨z, h_step_25586, rfl⟩
  have h_step_24819 : IsAffineOpen (g ''ᵁ (U : T.Opens)) :=
    (U.2 : IsAffineOpen (U : T.Opens)).image_of_isOpenImmersion g
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) :=
    aux_surjective_lem_17 (Scheme.Hom.appIso g (U : T.Opens))
  refine ⟨IsRegularLocalRing.of_ringEquiv E.symm,
    ⟨g ''ᵁ (U : T.Opens), h_step_24819⟩, h_step_5611, n,
    fun i => (ConcreteCategory.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i), J, ?_, ?_⟩
  · refine of_local_ring_ring_hom_lem_3 E.symm n _ _ ?_ aux_sym_5649
    intro i
    have h_step_41252 := scheme_eq_lem_55 g (U : T.Opens) z h_step_25586 h_step_5611 (F i)
    rw [← hE] at h_step_41252
    rw [← h_step_41252, E.symm_apply_apply]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I g U
    rw [aux_sym_8526] at h1
    have h2 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.span {∏ i ∈ J, F i})
        = Ideal.span {∏ i ∈ J,
            (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i)} := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    have h3 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
          (I.ideal ⟨g ''ᵁ (U : T.Opens), h_step_24819⟩))
        = I.ideal ⟨g ''ᵁ (U : T.Opens), h_step_24819⟩ :=
      Ideal.map_comap_of_surjective _ hsurj _
    exact (h3.symm.trans
      (congrArg (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv))
        h1.symm)).trans h2

theorem aux_lem_16500 (d : AuxNs3964 k f s) [LocallyOfFinitePresentation f] :
    AuxNs4531 (schemeSheafDef_13 s.auxDef_109 (aux_sym_6247 f)) := by
  refine of_scheme_sheaf_lem_281 _ ?_
  intro y
  obtain ⟨i, z, hz⟩ := d.aux_eq_lem_6346 y
  refine ⟨(d.seq i).top, d.auxDef_2766 i, inferInstance, z, hz, ?_⟩
  rw [d.comap_eq_lem_38 i]
  exact (d.fld_765 i).2.2.2.2.2

end AuxNs3964

end AuxNs6572
