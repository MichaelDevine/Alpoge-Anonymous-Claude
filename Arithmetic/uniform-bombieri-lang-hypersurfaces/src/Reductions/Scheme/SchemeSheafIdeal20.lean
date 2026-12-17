import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2495

namespace AuxNs2538

variable {T : AuxNs6492.{u}}

abbrev aux_sym_2433 (D : AuxNs2538 T) (i : D.idx) : Scheme.{u} := (D.fld_601 i).toScheme

abbrev auxDef_6144 (D : AuxNs2538 T) (i : D.idx) : D.aux_sym_2433 i ⟶ D.aux_sym_134 :=
  Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i

theorem scheme_lem_104 (D : AuxNs2538 T) (i : D.idx) :
    IsOpenImmersion (D.auxDef_6144 i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i)
  infer_instance

instance h_step_22023 (D : AuxNs2538 T) (i : D.idx) :
    IsOpenImmersion (D.auxDef_6144 i) :=
  scheme_lem_104 D i

theorem aux_lem_7655 (D : AuxNs2538 T) (i : D.idx) :
    IsClosedImmersion (D.auxDef_6144 i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i)
  infer_instance

instance h_step_32732 (D : AuxNs2538 T) (i : D.idx) :
    IsClosedImmersion (D.auxDef_6144 i) :=
  aux_lem_7655 D i

theorem aux_lem_6082 (D : AuxNs2538 T) (i : D.idx) :
    QuasiCompact (D.auxDef_6144 i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i)
  infer_instance

instance h_step_8308 (D : AuxNs2538 T) (i : D.idx) :
    QuasiCompact (D.auxDef_6144 i) :=
  aux_lem_6082 D i

theorem aux_eq_lem_9484 (D : AuxNs2538 T) (i : D.idx) :
    D.auxDef_6144 i ≫ D.auxDef_6827 = (D.fld_601 i).ι := by
  exact eq_of_scheme_lem_139 T.scheme D.fld_601 i

theorem eq_of_scheme_lem_478 (D : AuxNs2538 T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.auxDef_6144 i ≫ D.auxDef_6827 ≫ h = (D.fld_601 i).ι ≫ h := by
  exact eq_of_scheme_lem_519 T.scheme D.fld_601 i h

theorem aux_mem_lem_2012 (D : AuxNs2538 T) (i : D.idx) (y : D.aux_sym_2433 i) :
    D.auxDef_6827.base ((D.auxDef_6144 i).base y) ∈ D.fld_601 i := by
  have hmem : D.auxDef_6827.base ((D.auxDef_6144 i).base y) ∈ Set.range (D.fld_601 i).ι.base := by
    rw [← aux_eq_lem_9484 D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem comap_eq_lem_8 (D : AuxNs2538 T) (i : D.idx) :
    (schemeSheafDef_75 (D.auxDef_6144 i) (D.aux_sym_1279 i)).comap (D.auxDef_6144 i) = D.aux_sym_1279 i :=
  AuxNs6572.comap_eq_of_scheme_sheaf_lem_60 (D.aux_sym_1279 i) (D.auxDef_6144 i)

private theorem scheme_eq_of_sheaf_lem_12 {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : schemeSheafDef_75 f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem subsingleton_of_scheme_lem_3 (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem scheme_eq_lem_33 {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact subsingleton_of_scheme_lem_3 Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem aux_eq_lem_6670 (D : AuxNs2538 T) {i j : D.idx} (hij : j ≠ i)
    (W : D.aux_sym_134.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.aux_sym_134), y ∈ Set.range (D.auxDef_6144 i).base) :
    (schemeSheafDef_75 (D.auxDef_6144 j) (D.aux_sym_1279 j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [scheme_eq_of_sheaf_lem_12]
  refine scheme_eq_lem_33 ((D.aux_sym_1279 j).subschemeι ≫ D.auxDef_6144 j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, aux_sym_6589⟩ := hsub _ hz
  have hcomp : ((D.aux_sym_1279 j).subschemeι ≫ D.auxDef_6144 j).base z
      = (D.auxDef_6144 j).base ((D.aux_sym_1279 j).subschemeι.base z) := rfl
  exact aux_ne_lem_147 (fun t : D.idx => (D.fld_601 t).toScheme) hij
    ((D.aux_sym_1279 j).subschemeι.base z) v (hcomp.symm.trans aux_sym_6589.symm)

theorem comap_eq_lem_28 (D : AuxNs2538 T) (i : D.idx) :
    D.sheafIInfDef.comap (D.auxDef_6144 i) = D.aux_sym_1279 i := by
  have h_step_3722 : D.sheafIInfDef
      = ⨅ j : D.idx, schemeSheafDef_75 (D.auxDef_6144 j) (D.aux_sym_1279 j) := rfl
  refine le_antisymm ?_ ?_
  · rw [h_step_3722]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.auxDef_6144 i) (iInf_le _ i))
      (le_of_eq (comap_eq_lem_8 D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.auxDef_6144 i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.auxDef_6144 i)
    have hle : V.1 ≤ (D.auxDef_6144 i) ⁻¹ᵁ ((D.auxDef_6144 i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.auxDef_6144 i) ''ᵁ V.1) : D.aux_sym_134.Opens) : Set ↥D.aux_sym_134),
        y ∈ Set.range (D.auxDef_6144 i).base := by
      rintro y ⟨v, aux_sym_6589, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 D.sheafIInfDef (D.auxDef_6144 i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13
      (schemeSheafDef_75 (D.auxDef_6144 i) (D.aux_sym_1279 i)) (D.auxDef_6144 i) ⟨_, hW⟩ V hle
    have h3 : D.sheafIInfDef.ideal ⟨_, hW⟩
        = (schemeSheafDef_75 (D.auxDef_6144 i) (D.aux_sym_1279 i)).ideal ⟨_, hW⟩ := by
      rw [h_step_3722]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [aux_eq_lem_6670 D hj _ hW hsub]
        exact le_top
    have h4 : (D.sheafIInfDef.comap (D.auxDef_6144 i)).ideal V = (D.aux_sym_1279 i).ideal V := by
      rw [h1, h3, ← h2, comap_eq_lem_8 D i]
    exact le_of_eq h4.symm

abbrev auxDef_8932 (D : AuxNs2538 T) (i : D.idx) : D.aux_sym_134.Opens :=
  (D.auxDef_6144 i).opensRange

theorem aux_eq_lem_5324 (D : AuxNs2538 T) (i : D.idx) :
    Set.range (D.auxDef_6144 i).base = Set.range (D.auxDef_8932 i).ι.base :=
  (Scheme.Opens.range_ι (D.auxDef_8932 i)).symm

abbrev schemeDef_276 (D : AuxNs2538 T) (i : D.idx) :
    D.aux_sym_2433 i ≅ (D.auxDef_8932 i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.auxDef_6144 i) (D.auxDef_8932 i).ι (aux_eq_lem_5324 D i)

theorem aux_eq_lem_16200 (D : AuxNs2538 T) (i : D.idx) :
    (D.schemeDef_276 i).hom ≫ (D.auxDef_8932 i).ι = D.auxDef_6144 i := by
  show (IsOpenImmersion.isoOfRangeEq (D.auxDef_6144 i) (D.auxDef_8932 i).ι
      (aux_eq_lem_5324 D i)).hom ≫ (D.auxDef_8932 i).ι = D.auxDef_6144 i
  simp

theorem aux_eq_lem_12024 (D : AuxNs2538 T) (i : D.idx) :
    (D.auxDef_8932 i).ι ≫ D.auxDef_6827 = (D.schemeDef_276 i).inv ≫ (D.fld_601 i).ι := by
  have h : (D.schemeDef_276 i).inv ≫ D.auxDef_6144 i = (D.auxDef_8932 i).ι := by
    simp [AuxNs2538.schemeDef_276]
  rw [← h, Category.assoc, aux_eq_lem_9484]

theorem aux_eq_lem_9043 (D : AuxNs2538 T) (x : ↥D.aux_sym_134) :
    ∃ (i : D.idx) (y : D.aux_sym_2433 i), (D.auxDef_6144 i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.fld_601 j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i).base y = x
  simpa using hx

theorem aux_mem_lem_2609 (D : AuxNs2538 T) (x : ↥D.aux_sym_134) :
    ∃ i : D.idx, x ∈ D.auxDef_8932 i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.fld_601 j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.fld_601 j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.fld_601 j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.auxDef_6144 i).base := ⟨y, hx'⟩
  exact hmem

theorem aux_lem_5718 (D : AuxNs2538 T) (i : D.idx) (h : IsAffineOpen (D.fld_601 i)) :
    IsAffineOpen (D.auxDef_8932 i) := by
  have hA : IsAffine ((D.fld_601 i).toScheme) := h
  have hO : IsOpenImmersion (D.auxDef_6144 i) := scheme_lem_104 D i
  exact isAffineOpen_opensRange (D.auxDef_6144 i)

theorem comap_eq_of_sheaf_lem_4 (D : AuxNs2538 T) (i : D.idx) (J : D.aux_sym_134.IdealSheafData) :
    schemeSheafComapDef_13 J (D.auxDef_8932 i) = (J.comap (D.auxDef_6144 i)).comap (D.schemeDef_276 i).inv := by
  have h : (D.schemeDef_276 i).inv ≫ D.auxDef_6144 i = (D.auxDef_8932 i).ι := by
    simp [AuxNs2538.schemeDef_276]
  rw [comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp, h]

theorem comap_lem_31 (D : AuxNs2538 T) (i : D.idx) :
    schemeSheafComapDef_13 D.sheafIInfDef (D.auxDef_8932 i) =
      (D.aux_sym_1279 i).comap (D.schemeDef_276 i).inv := by
  rw [comap_eq_of_sheaf_lem_4 D i D.sheafIInfDef, comap_eq_lem_28 D i]

theorem i_inf_eq_lem_20 (D : AuxNs2538 T) :
    D.sheafIInfDef = ⨅ i : D.idx, schemeSheafDef_75 (D.auxDef_6144 i) (D.aux_sym_1279 i) :=
  rfl

theorem aux_le_lem_323 (D : AuxNs2538 T) (i : D.idx) :
    D.sheafIInfDef ≤ schemeSheafDef_75 (D.auxDef_6144 i) (D.aux_sym_1279 i) := by
  rw [i_inf_eq_lem_20]
  exact iInf_le _ i

theorem aux_lem_4904 (D : AuxNs2538 T) :
    AuxNs2242.AuxNs6761 D.auxDef_6827 := by
  intro x
  obtain ⟨i, hi⟩ := D.aux_mem_lem_2609 x
  refine ⟨D.auxDef_8932 i, hi, ?_⟩
  rw [aux_eq_lem_12024 D i]
  infer_instance

theorem comap_of_sheaf_lem (D : AuxNs2538 T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    schemeSheafComapDef_13 (J.comap D.auxDef_6827) (D.auxDef_8932 i) =
      (schemeSheafComapDef_13 J (D.fld_601 i)).comap (D.schemeDef_276 i).inv := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, aux_eq_lem_12024]

private theorem aux_lem_14730 (D : AuxNs2538 T) (i : D.idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) :
    ((D.schemeDef_276 i).inv ≫ c.map) ≫ schemeDef_107 T.base n =
      (D.auxDef_8932 i).ι ≫ (D.auxDef_6827 ≫ T.aux_sym_535) := by
  rw [Category.assoc, c.fld_2632, ← Category.assoc, ← aux_eq_lem_12024,
    Category.assoc]

private theorem aux_lem_3988 (D : AuxNs2538 T) (i : D.idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) :
    Etale ((D.schemeDef_276 i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.fld_2378
  have h2 : IsIso ((D.schemeDef_276 i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.schemeDef_276 i).inv) := inferInstance
  have h4 : Etale ((D.schemeDef_276 i).inv) := inferInstance
  infer_instance

def auxDef_4356 (D : AuxNs2538 T) (i : D.idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) :
    AuxNs4495 (D.auxDef_6827 ≫ T.aux_sym_535) (D.auxDef_8932 i) n where
  map := (D.schemeDef_276 i).inv ≫ c.map
  fld_2632 := aux_lem_14730 D i c
  fld_2378 := aux_lem_3988 D i c

theorem aux_eq_lem_2961 (D : AuxNs2538 T) (i : D.idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) :
    (D.auxDef_4356 i c).map = (D.schemeDef_276 i).inv ≫ c.map := rfl

theorem comap_eq_of_finset_lem_9 (D : AuxNs2538 T) (i : D.idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) (S : Finset (Fin n)) :
    (D.auxDef_4356 i c).finsetDef_119 S = (c.finsetDef_119 S).comap (D.schemeDef_276 i).inv := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2, aux_eq_lem_2961,
    ← Scheme.IdealSheafData.comap_comp]

private theorem eq_of_ideal_ring_hom_lem_12 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_step_4818 : a = x := hinj hax
    rw [h_step_4818] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_step_4818 : a = x := hinj hax
    rw [h_step_4818] at ha
    exact ha

private theorem le_of_scheme_lem_3 {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem eq_of_scheme_lem_302 {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (le_of_scheme_lem_3 V) = V.topIso.inv := by
  simp
  rfl

private theorem eq_of_scheme_sheaf_lem_352 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have aux_sym_6793 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (le_of_scheme_lem_3 V)
  have aux_sym_4295 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (le_of_scheme_lem_3 V)
  rw [h] at aux_sym_6793
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_3 V))) := by
    rw [eq_of_scheme_lem_302 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (le_of_scheme_lem_3 V))) := by
    rw [eq_of_scheme_lem_302 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact eq_of_ideal_ring_hom_lem_12 _ hinj hsurj (aux_sym_6793.symm.trans aux_sym_4295)

private theorem eq_of_scheme_sheaf_lem_305 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine eq_of_scheme_sheaf_lem_352 W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem eq_of_sheaf_comap_lem_3 (D : AuxNs2538 T) {J J' : D.aux_sym_134.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.auxDef_6144 i) = J'.comap (D.auxDef_6144 i)) : J = J' := by
  refine eq_of_scheme_sheaf_lem_305 (fun i : D.idx => D.auxDef_8932 i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.aux_mem_lem_2609 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := comap_eq_of_sheaf_lem_4 D i J
    have h2 := comap_eq_of_sheaf_lem_4 D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem le_of_ideal_ring_hom_lem {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have h_step_26421 : b = a := hinj hba
  rwa [h_step_26421] at hb

private theorem le_of_scheme_sheaf_lem_89 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have aux_sym_5336 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (le_of_scheme_lem_3 V)
  have aux_sym_5555 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (le_of_scheme_lem_3 V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [aux_sym_5336, aux_sym_5555, eq_of_scheme_lem_302 V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact le_of_ideal_ring_hom_lem _ hinj hsurj hle

private theorem le_of_scheme_sheaf_lem_51 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem le_of_sheaf_comap_lem_2 (D : AuxNs2538 T) {J J' : D.aux_sym_134.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.auxDef_6144 i) ≤ J'.comap (D.auxDef_6144 i)) : J ≤ J' := by
  classical
  choose h_step_10502 h_step_52506 using D.aux_mem_lem_2609
  refine le_of_scheme_sheaf_lem_51 (fun y => D.auxDef_8932 (h_step_10502 y)) h_step_52506 ?_
  intro y W hW h_step_32225
  refine le_of_scheme_sheaf_lem_89 W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.auxDef_6144 (h_step_10502 y)).base := by
    rw [Scheme.Opens.range_ι, aux_eq_lem_5324 D (h_step_10502 y), Scheme.Opens.range_ι]
    exact h_step_32225
  have hg : IsOpenImmersion.lift (D.auxDef_6144 (h_step_10502 y)) W.ι hrange ≫ D.auxDef_6144 (h_step_10502 y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.auxDef_6144 (h_step_10502 y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.auxDef_6144 (h_step_10502 y))).comap
        (IsOpenImmersion.lift (D.auxDef_6144 (h_step_10502 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.auxDef_6144 (h_step_10502 y))).comap
        (IsOpenImmersion.lift (D.auxDef_6144 (h_step_10502 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (h_step_10502 y))

theorem aux_lem_2299 (D : AuxNs2538 T) : Etale D.auxDef_6827 := by
  exact of_scheme_lem_40 T.scheme D.fld_601

instance h_step_34012 (D : AuxNs2538 T) : Etale D.auxDef_6827 :=
  aux_lem_2299 D

theorem aux_lem_30030 (D : AuxNs2538 T) : Smooth D.auxDef_6827 := by
  have het : Etale D.auxDef_6827 := aux_lem_2299 D
  infer_instance

instance h_step_15945 (D : AuxNs2538 T) : Smooth D.auxDef_6827 :=
  aux_lem_30030 D

theorem aux_lem_32917 (D : AuxNs2538 T) : Flat D.auxDef_6827 := by
  have he : Etale D.auxDef_6827 := aux_lem_2299 D
  have hs : Smooth D.auxDef_6827 := inferInstance
  infer_instance

theorem aux_lem_27059 (D : AuxNs2538 T) : LocallyOfFiniteType D.auxDef_6827 := by
  exact of_scheme_lem_121 T.scheme D.fld_601

instance h_step_21182 (D : AuxNs2538 T) : LocallyOfFiniteType D.auxDef_6827 :=
  aux_lem_27059 D

theorem surjective_of_i_sup_lem (D : AuxNs2538 T) (h : iSup D.fld_601 = ⊤) :
    Surjective D.auxDef_6827 := by
  exact surjective_of_scheme_i_sup_lem_2 T.scheme D.fld_601 h

theorem aux_lem_17819 (D : AuxNs2538 T) (h : ∀ i : D.idx, IsAffineOpen (D.fld_601 i)) :
    IsAffine D.aux_sym_134 := by
  exact of_scheme_lem_150 T.scheme D.fld_601 h

private theorem scheme_subsingleton_lem_2 (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem aux_lem_1900 (D : AuxNs2538 T)
    (h : ∀ i : D.idx, IsAffineOpen (D.fld_601 i)) :
    QuasiCompact (D.auxDef_6827 ≫ T.aux_sym_535) := by
  have h_step_40528 : IsAffine D.aux_sym_134 := aux_lem_17819 D h
  have hcs : CompactSpace ↥D.aux_sym_134 := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := scheme_subsingleton_lem_2 T.base
  exact AlgebraicGeometry.of_scheme_compact_lem
    (D.auxDef_6827 ≫ T.aux_sym_535)

theorem aux_lem_8272 (D : AuxNs2538 T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n),
      D.aux_sym_1279 i = ⊤ ∨ ∃ j : Fin n, D.aux_sym_1279 i = c.finsetDef_119 {j}) :
    schemeSheafDef_14 (D.auxDef_6827 ≫ T.aux_sym_535) D.sheafIInfDef := by
  refine AuxNs6572.of_sheaf_lem_19 D.sheafIInfDef ?_
  intro x
  obtain ⟨i, hi⟩ := D.aux_mem_lem_2609 x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.auxDef_8932 i, hi, n, D.auxDef_4356 i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [comap_lem_31 D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [comap_lem_31 D i, hj]
    exact (comap_eq_of_finset_lem_9 D i c {j}).symm

theorem aux_lem_33384 (D : AuxNs2538 T)
    (halt : ∀ i : D.idx, D.aux_sym_1279 i = ⊤ ∨
      ∃ (n : ℕ) (c : AuxNs4495 T.aux_sym_535 (D.fld_601 i) n) (j : Fin n),
        D.aux_sym_1279 i = c.finsetDef_119 {j})
    (h_step_206 : ∀ i : D.idx, ∃ n : ℕ, Nonempty (AuxNs4495 T.aux_sym_535 (D.fld_601 i) n)) :
    schemeSheafDef_14 (D.auxDef_6827 ≫ T.aux_sym_535) D.sheafIInfDef := by
  refine aux_lem_8272 D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := h_step_206 i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem injective_of_scheme_lem_2 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem of_scheme_lem_421 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem of_scheme_lem_341 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem aux_subset_lem_142 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, aux_sym_8343⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (aux_sym_8343.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem aux_subset_lem_67 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact aux_subset_lem_142 hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem eq_of_continuous_lem_8 {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (h_step_38707 : IsClosed (Set.range φ))
    (h_step_15130 : IsOpen (Set.range φ)) (h_step_29639 : Continuous φ)
    (h_step_38371 : Function.Injective ψ) (h_step_50682 : IsOpenMap ψ)
    {Z Z' : Set Y} (aux_sym_5944 : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (h_step_14934 : z ∈ Z') (h_step_7754 : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have h_step_53857 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, h_step_55883, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, aux_sym_1386, aux_sym_5010⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ h_step_15130
      h_step_38707.isOpen_compl ⟨z, h_step_14934, h_step_7754⟩ ⟨w, h_step_55883, hwP⟩
    exact aux_sym_5010 aux_sym_1386
  have h_step_18094 : Z ⊆ Set.range φ := hsub.trans h_step_53857
  have h_step_10162 : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset h_step_18094
  have h_step_39782 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset h_step_53857
  have h_step_5657 : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← h_step_5657 (φ ⁻¹' Z), ← h_step_5657 (φ ⁻¹' Z'), h_step_10162, h_step_39782]
    exact heq
  have h_step_2030 : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (aux_subset_lem_67 h_step_38371 h_step_50682 (hZ'.preimage h_step_29639) h1.le)
      (aux_subset_lem_67 h_step_38371 h_step_50682 (aux_sym_5944.preimage h_step_29639) h1.ge)
  have h_step_10589 : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr h_step_38371 h_step_2030
  rw [← h_step_10162, ← h_step_39782, h_step_10589]

private theorem aux_le_lem_5680 {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    auxDef_11939 a ≤ auxDef_11939 b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, aux_eq_zero_lem_1136]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have h_step_8747 : b ≠ ⊥ := by
      intro aux_sym_989
      rw [aux_sym_989, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp h_step_8747
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have h_step_50744 : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [aux_eq_lem_8081, aux_eq_lem_8081]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn h_step_50744) 1

theorem aux_le_lem_6776 (D : AuxNs2538 T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    schemeDef_59 D.aux_sym_134 ≤ schemeDef_59 T.scheme := by
  have aux_sym_5302 : topologicalKrullDim ↥D.aux_sym_134 ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.aux_sym_134) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.auxDef_6827.base '' (Z : Set ↥D.aux_sym_134)),
        IsIrreducible.closure
          (Z.2.image ⇑D.auxDef_6827.base
            (TopCat.Hom.hom D.auxDef_6827.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.aux_sym_134) ⊆ (Z' : Set ↥D.aux_sym_134) := SetLike.coe_subset_coe.mpr hlt.le
    have h_step_49176 : ⇑D.auxDef_6827.base '' (Z : Set ↥D.aux_sym_134) ⊆
        ⇑D.auxDef_6827.base '' (Z' : Set ↥D.aux_sym_134) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono h_step_49176)) (fun h_step_12015 => ?_)
    have aux_sym_446 : closure (⇑D.auxDef_6827.base '' (Z : Set ↥D.aux_sym_134))
        = closure (⇑D.auxDef_6827.base '' (Z' : Set ↥D.aux_sym_134)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) h_step_12015
    have h_step_31802 : IsIrreducible (Z' : Set ↥D.aux_sym_134) := Z'.2
    obtain ⟨z, h_step_14934⟩ := h_step_31802.nonempty
    obtain ⟨i, y, hy⟩ := D.aux_eq_lem_9043 z
    have hclosed : IsClosed (Set.range ⇑(D.auxDef_6144 i).base) :=
      AuxNs6572.aux_lem_9982 ..
    have hcomp : ∀ x : ↥(D.aux_sym_2433 i),
        ⇑D.auxDef_6827.base (⇑(D.auxDef_6144 i).base x) = ⇑(D.fld_601 i).ι.base x := fun x =>
      congrArg (fun f : D.aux_sym_2433 i ⟶ T.scheme => ⇑f.base x) (aux_eq_lem_9484 D i)
    have h_step_29191 : (Z : Set ↥D.aux_sym_134) = (Z' : Set ↥D.aux_sym_134) :=
      eq_of_continuous_lem_8 (g := ⇑D.auxDef_6827.base) (φ := ⇑(D.auxDef_6144 i).base)
        (ψ := ⇑(D.fld_601 i).ι.base) hcomp hclosed
        (of_scheme_lem_341 (D.auxDef_6144 i))
        (TopCat.Hom.hom (D.auxDef_6144 i).base).continuous
        (injective_of_scheme_lem_2 (D.fld_601 i).ι)
        (of_scheme_lem_421 (D.fld_601 i).ι)
        Z.3 Z'.3 h_step_31802 h_step_14934 ⟨y, hy⟩ hsub aux_sym_446
    exact hlt.ne (SetLike.coe_injective h_step_29191)
  rw [eq_of_scheme_lem_418, eq_of_scheme_lem_418]
  exact aux_le_lem_5680 aux_sym_5302 h

end AuxNs2538

end AuxNs2495

end AuxNs6572

end
