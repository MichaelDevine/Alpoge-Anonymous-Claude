import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeSheafDef_76 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem of_scheme_sheaf_lem_98 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((schemeSheafDef_76 F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def schemeSheafDef_15 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (schemeSheafDef_76 F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι

theorem scheme_eq_of_sheaf_lem_5 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    schemeSheafDef_15 F T = Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι := rfl

def auxDef_72 {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (schemeSheafDef_15 F T).ker

theorem eq_of_scheme_sheaf_lem_99 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    auxDef_72 F T = (schemeSheafDef_15 F T).ker := rfl

theorem comap_eq_of_scheme_sheaf_lem_200 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    schemeSheafComapDef_18 π Z D = schemeSheafDef_15 (Z.comap π) (D.comap π) := rfl

theorem comap_eq_of_scheme_sheaf_lem_8 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    schemeSheafDef_9 π Z D = auxDef_72 (Z.comap π) (D.comap π) := rfl

private theorem eq_of_scheme_sheaf_lem_122 {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(schemeSheafDef_15 F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (schemeSheafDef_76 F T) p ∈
        ((schemeSheafDef_76 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [of_scheme_sheaf_lem_98] at hp
    show T.subschemeι (Scheme.Opens.ι (schemeSheafDef_76 F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((schemeSheafDef_76 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [of_scheme_sheaf_lem_98]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (schemeSheafDef_76 F T) p) = T.subschemeι q
    rw [hp]

theorem of_scheme_sheaf_lem_35 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.Opens) :
    QuasiCompact (schemeSheafDef_15 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (schemeSheafDef_76 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V)) ≫
      (schemeSheafComapDef_13 T V).subschemeι)
  have h_step_4015 : Set.range ⇑(schemeSheafDef_15 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [eq_of_scheme_sheaf_lem_122, comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.comap_of_sheaf_lem_21]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have h_step_22528 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have h_step_7688 : IsCompact (⇑(schemeSheafDef_15 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo h_step_22528
  have h_step_5657 : IsCompact (⇑(schemeSheafDef_15 F T) ''
      (⇑(schemeSheafDef_15 F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := h_step_7688.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, eq_of_scheme_sheaf_lem_122] at h_step_5657
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact h_step_5657
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have h_step_26588 : IsCompact (⇑(schemeSheafDef_15 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V)) ''
      (⇑(schemeSheafDef_15 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, h_step_4015]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr h_step_26588

private theorem compact_of_scheme_lem_4 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem compact_mem_of_scheme_lem {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => compact_of_scheme_lem_4 i.2 hS⟩

private theorem compact_of_scheme_lem_5 {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => compact_mem_of_scheme_lem y
  choose V hVopen h_step_31131 hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, h_step_31131 y⟩)
  have h_step_12015 : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [h_step_12015]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem of_scheme_sheaf_lem_5 {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (schemeSheafDef_15 F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι)
  have h_step_26588 : IsCompact (⇑(schemeSheafDef_15 F T) '' (⇑(schemeSheafDef_15 F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, eq_of_scheme_sheaf_lem_122]
    exact compact_of_scheme_lem_5 hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr h_step_26588

theorem of_scheme_sheaf_lem_60 {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (schemeSheafDef_15 F T) := by
  have h_step_13798 := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι)
  have : NoetherianSpace ((schemeSheafDef_76 F T).toScheme) :=
    h_step_13798.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem ideal_comap_eq_lem {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem ring_hom_eq_of_scheme_lem_6 {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem comap_eq_of_scheme_lem_34 {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (ring_hom_eq_of_scheme_lem_6 _ _).symm
  simp
  exact ideal_comap_eq_lem _

private theorem of_scheme_lem_145 {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem le_of_scheme_lem_23 {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem eq_of_scheme_lem_396 {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (aux_sym_6589 : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := aux_sym_6589
  have h1 : QuasiCompact (a ≫ v) := of_scheme_lem_145 ha hu
  have h2 : QuasiCompact (b ≫ u) := of_scheme_lem_145 hb aux_sym_6589
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact le_of_scheme_lem_23 b u
  · rw [← ha]
    exact le_of_scheme_lem_23 a v

private theorem eq_of_scheme_lem_12 {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem iff_of_scheme_sheaf_lem_7 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((schemeSheafDef_76 F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [of_scheme_sheaf_lem_98]
  exact Iff.rfl

private theorem comap_eq_of_scheme_sheaf_lem_185 {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have aux_sym_5181 : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← comap_eq_of_scheme_lem_34,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) aux_sym_5181.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) aux_sym_5181.ge, by simp⟩⟩

private theorem comap_eq_of_scheme_sheaf_lem_81 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (schemeSheafDef_15 F T ⁻¹ᵁ V).toScheme,
      a ≫ (schemeSheafDef_15 F T ∣_ V) = schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := comap_eq_of_scheme_sheaf_lem_185 T V
  have h_step_53920 : (Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, scheme_eq_of_sheaf_lem_5 (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have h_step_52806 : Set.range ⇑(Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (schemeSheafDef_76 F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, iff_of_scheme_sheaf_lem_7]
    have hx : Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) x) := eq_of_scheme_lem_12 h_step_53920 x
    rw [key]
    intro hcon
    refine (iff_of_scheme_sheaf_lem_7 (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.comap_of_sheaf_lem_21]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (schemeSheafDef_76 F T).toScheme,
      c ≫ Scheme.Opens.ι (schemeSheafDef_76 F T)
        = Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (schemeSheafDef_76 F T))
      (Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) h_step_52806, by simp⟩
  have hc' : c ≫ schemeSheafDef_15 F T
      = schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (schemeSheafDef_76 F T)) ≫ T.subschemeι
        = schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact h_step_53920
    rw [scheme_eq_of_sheaf_lem_5 F T, ← Category.assoc]
    exact h0
  have h_step_14669 : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show schemeSheafDef_15 F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : schemeSheafDef_15 F T (c x)
        = V.ι (schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) x) := eq_of_scheme_lem_12 hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (schemeSheafDef_15 F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V)) c h_step_14669, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem comap_eq_of_scheme_sheaf_lem_137 {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (schemeSheafDef_15 F T ⁻¹ᵁ V).toScheme ⟶
        (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ schemeSheafDef_15 (F.comap V.ι) (T.comap V.ι) = schemeSheafDef_15 F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := comap_eq_of_scheme_sheaf_lem_185 T V
  have h_step_19743 : Set.range ⇑(Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (schemeSheafDef_76 F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) y
        ∈ ((schemeSheafDef_15 F T ⁻¹ᵁ V : ((schemeSheafDef_76 F T).toScheme).Opens) :
            Set ↥((schemeSheafDef_76 F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (schemeSheafDef_15 F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (schemeSheafDef_76 F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (schemeSheafDef_76 F T)) h_step_19743, by simp⟩
  have h_step_10369 : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, iff_of_scheme_sheaf_lem_7, SetLike.mem_coe,
      Scheme.IdealSheafData.comap_of_sheaf_lem_21]
    have hy : Scheme.Opens.ι (schemeSheafDef_76 F T)
          (Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) y)
        ∈ ((schemeSheafDef_76 F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (schemeSheafDef_76 F T)
            (Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        eq_of_scheme_lem_12 hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        eq_of_scheme_lem_12 (morphismRestrict_ι T.subschemeι V) (w y)
      have aux_sym_7858 : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (schemeSheafDef_76 F T)
              (Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) y) :=
        eq_of_scheme_lem_12 hw y
      rw [e1, e2, aux_sym_7858]
    rw [key]
    exact (iff_of_scheme_sheaf_lem_7 F T _).mp hy
  obtain ⟨b, aux_sym_989⟩ : ∃ b : (schemeSheafDef_15 F T ⁻¹ᵁ V).toScheme ⟶
      (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (schemeSheafDef_76 (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) h_step_10369, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (schemeSheafDef_15 F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (schemeSheafDef_76 F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, scheme_eq_of_sheaf_lem_5 (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, aux_sym_989, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem eq_of_scheme_sheaf_lem_154 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.Opens) :
    schemeSheafComapDef_13 (auxDef_72 F T) V = auxDef_72 (schemeSheafComapDef_13 F V) (schemeSheafComapDef_13 T V) := by
  have h_step_41217 := of_scheme_sheaf_lem_35 F T V
  rw [comap_eq_of_scheme_sheaf_lem_196, eq_of_scheme_sheaf_lem_99, comap_eq_of_scheme_lem_34, eq_of_scheme_sheaf_lem_99]
  obtain ⟨a, ha⟩ := comap_eq_of_scheme_sheaf_lem_81 F T V
  obtain ⟨b, hb⟩ := comap_eq_of_scheme_sheaf_lem_137 F T V
  exact eq_of_scheme_lem_396 _ _ inferInstance h_step_41217 b a hb ha

private theorem iff_of_scheme_lem_15 {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem eq_of_scheme_sheaf_lem_170 {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem scheme_le_lem_6 {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem iff_of_scheme_lem_8 {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem iff_of_scheme_lem_17 {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, aux_sym_6589⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [aux_sym_6589]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem ring_hom_eq_of_scheme_sheaf_lem {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem iff_of_scheme_sheaf_lem_28 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (auxDef_72 F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have h_step_55807 : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have h_step_32330 : Scheme.Opens.ι (schemeSheafDef_76 F T) ''ᵁ
        (Scheme.Opens.ι (schemeSheafDef_76 F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, eq_of_scheme_sheaf_lem_170 F V t ht, Scheme.preimage_basicOpen]
  have h_step_54194 : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (schemeSheafDef_76 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (schemeSheafDef_76 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (scheme_le_lem_6 (schemeSheafDef_76 F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact iff_of_scheme_lem_8 h_step_32330 _ _ z
  have hS : f ∈ (auxDef_72 F T).ideal V ↔ ((schemeSheafDef_15 F T).app V.1).hom f = 0 := by
    rw [eq_of_scheme_sheaf_lem_99, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← ring_hom_eq_of_scheme_sheaf_lem T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (schemeSheafDef_76 F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [h_step_54194 ((T.subschemeι.app V.1).hom f),
      iff_of_scheme_lem_17 h_step_55807 ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem eq_of_scheme_sheaf_lem_67 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (h_step_39332 : T.ideal V = Ideal.span {t} * J)
    (aux_sym_5952 : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (auxDef_72 F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have h_step_7145 : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine aux_sym_5952 g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [iff_of_scheme_sheaf_lem_28 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [h_step_39332] at hn
    exact h_step_7145 n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [h_step_39332, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem eq_of_scheme_sheaf_lem_13 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (auxDef_72 F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, iff_of_scheme_sheaf_lem_28 F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem eq_of_scheme_sheaf_lem_310 {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (schemeSheafDef_15 F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (auxDef_72 F T).ideal V = T.ideal V := by
  ext f
  rw [iff_of_scheme_sheaf_lem_28 F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem eq_of_scheme_sheaf_lem_88 {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (aux_sym_5944 : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    schemeSheafDef_9 π Z D = schemeSheafDef_9 π' Z' D' := by
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D, comap_eq_of_scheme_sheaf_lem_8 π' Z' D', aux_sym_5944, hD]

theorem eq_of_scheme_sheaf_lem_79 {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    schemeSheafDef_9 (g ≫ U.ι) Z D = schemeSheafDef_9 g (schemeSheafComapDef_13 Z U) (schemeSheafComapDef_13 D U) := by
  refine eq_of_scheme_sheaf_lem_88 (g ≫ U.ι) g Z D (schemeSheafComapDef_13 Z U)
    (schemeSheafComapDef_13 D U) ?_ ?_
  · simp [comap_eq_of_scheme_sheaf_lem_196, Scheme.IdealSheafData.comap_comp]
  · simp [comap_eq_of_scheme_sheaf_lem_196, Scheme.IdealSheafData.comap_comp]

theorem eq_of_scheme_sheaf_lem_172 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z D)] (V : X₁.Opens) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) V = schemeSheafDef_9 (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D, comap_eq_of_scheme_sheaf_lem_8 (V.ι ≫ π) Z D,
    eq_of_scheme_sheaf_lem_154 (Z.comap π) (D.comap π) V, comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem of_scheme_sheaf_lem_283 {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (schemeSheafDef_15 F T)) :
    QuasiCompact (schemeSheafDef_15 F' T') := by
  subst hF
  subst hT
  exact h

theorem of_scheme_sheaf_lem_129 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)] (V : X₁.Opens) :
    QuasiCompact (schemeSheafComapDef_18 (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  have h2 : QuasiCompact (schemeSheafDef_15 (schemeSheafComapDef_13 (Z.comap π) V)
      (schemeSheafComapDef_13 (D.comap π) V)) :=
    of_scheme_sheaf_lem_35 (Z.comap π) (D.comap π) V
  have aux_sym_5944 : schemeSheafComapDef_13 (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [comap_eq_of_scheme_sheaf_lem_196, Scheme.IdealSheafData.comap_comp]
  have hD : schemeSheafComapDef_13 (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [comap_eq_of_scheme_sheaf_lem_196, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (schemeSheafDef_15 (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact of_scheme_sheaf_lem_283 aux_sym_5944 hD h2

theorem comap_iff_of_scheme_sheaf_lem_10 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (schemeSheafComapDef_18 π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (schemeSheafDef_9 π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D]
  exact iff_of_scheme_sheaf_lem_28 (Z.comap π) (D.comap π) V t ht f

theorem comap_eq_of_scheme_sheaf_lem_130 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (schemeSheafDef_9 π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D]
  exact eq_of_scheme_sheaf_lem_310 (Z.comap π) (D.comap π) V t ht hu

theorem eq_of_scheme_sheaf_lem_267 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (h_step_37921 : (D.comap π).ideal V = Ideal.span {t} * J)
    (aux_sym_5952 : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (schemeSheafDef_9 π Z D).ideal V = J := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D]
  exact eq_of_scheme_sheaf_lem_67 (Z.comap π) (D.comap π) V t ht J h_step_37921 aux_sym_5952

theorem eq_of_scheme_sheaf_lem_144 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (schemeSheafDef_9 π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (schemeSheafComapDef_18 π Z D))
  rw [comap_eq_of_scheme_sheaf_lem_8 π Z D]
  exact eq_of_scheme_sheaf_lem_13 (Z.comap π) (D.comap π) V t ht m hm

theorem of_scheme_sheaf_lem_53 {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (schemeSheafComapDef_18 π Z D) := by
  show QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π))
  exact of_scheme_sheaf_lem_60 (Z.comap π) (D.comap π)

end AuxNs6572
