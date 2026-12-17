import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafOption3
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs16

abbrev schemeDef_235 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem scheme_comap_le_of_sheaf_lem {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem scheme_comap_le_of_sheaf_lem_2 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem comap_eq_of_scheme_sheaf_lem_4 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (scheme_comap_le_of_sheaf_lem f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (scheme_comap_le_of_sheaf_lem_2 f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (scheme_comap_le_of_sheaf_lem f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (scheme_comap_le_of_sheaf_lem_2 f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def schemeSheafComapDef_11 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (comap_eq_of_scheme_sheaf_lem_4 f I).choose

@[reassoc]
theorem comap_eq_of_scheme_sheaf_lem_7 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (schemeSheafComapDef_11 f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (comap_eq_of_scheme_sheaf_lem_4 f I).choose_spec

@[reassoc]
theorem eq_of_scheme_lem_93 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (schemeDef_235 e U).ι ≫ e.hom = (schemeDef_289 e U).hom ≫ U.ι := by
  rw [eq_of_scheme_lem_342, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem comap_eq_of_scheme_sheaf_lem_129 {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (schemeDef_289 e U).hom).subschemeι ≫ (schemeDef_235 e U).ι ≫ e.hom
      = (schemeSheafComapDef_11 (schemeDef_289 e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [eq_of_scheme_lem_93, ← Category.assoc, ← comap_eq_of_scheme_sheaf_lem_7, Category.assoc]

private theorem comap_eq_of_scheme_sheaf_lem_32 {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := comap_eq_of_scheme_sheaf_lem_22 g J 1
  rw [eq_of_sheaf_lem_61, eq_of_sheaf_lem_61] at h
  exact h

private theorem comap_subset_of_scheme_sheaf_lem_7 {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [comap_eq_of_scheme_sheaf_lem_32, comap_eq_of_scheme_sheaf_lem_32]
  exact Set.preimage_mono h

private theorem eq_of_scheme_lem_261 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem aux_mem_lem_1196 {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have h_step_5657 : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨h_step_5657, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have h_step_50408 : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre h_step_50408
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem comap_eq_of_scheme_sheaf_lem_186 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (schemeDef_235 e V).ι = (A.comap V.ι).comap (schemeDef_289 e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, eq_of_scheme_lem_93]

private theorem comap_eq_of_scheme_sheaf_lem_153 {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (schemeSheafComapDef_11 r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    comap_eq_of_scheme_sheaf_lem_7]

private theorem comap_subset_of_scheme_sheaf_lem_6 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (schemeDef_235 e V).ι).support :
        Set ↥(schemeDef_235 e V).toScheme)
      ⊆ ((B.comap (schemeDef_289 e V).hom).support : Set ↥(schemeDef_235 e V).toScheme) := by
  rw [comap_eq_of_scheme_sheaf_lem_186]
  exact comap_subset_of_scheme_sheaf_lem_7 (schemeDef_289 e V) h

private theorem comap_of_scheme_sheaf_lem_71 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (schemeDef_289 e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (schemeDef_235 e V).ι).support :
        Set ↥(schemeDef_235 e V).toScheme)) := by
  rw [comap_eq_of_scheme_sheaf_lem_186, comap_eq_of_scheme_sheaf_lem_32 (schemeDef_289 e V) (A.comap V.ι), ← eq_of_scheme_lem_261,
    ← comap_eq_of_scheme_sheaf_lem_7, eq_of_scheme_lem_261]
  exact h.preimage (schemeSheafComapDef_11 (schemeDef_289 e V) B).hom.continuous

private theorem comap_eq_of_scheme_sheaf_lem_170 {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (schemeDef_289 e V).hom).subschemeι ≫ (schemeDef_235 e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(schemeSheafComapDef_11 (schemeDef_289 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← eq_of_scheme_lem_261, ← eq_of_scheme_lem_261, Category.assoc, comap_eq_of_scheme_sheaf_lem_129]

private theorem option_eq_of_scheme_sheaf_lem {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem option_comap_eq_of_scheme_lem {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem comap_mem_of_scheme_sheaf_lem_5 {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (aux_sym_1383 : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        aux_sym_1383.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (schemeDef_289 e V).hom).subscheme)
    (hx : ((B.comap (schemeDef_289 e V).hom).subschemeι ≫ (schemeDef_235 e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (schemeDef_289 e V).hom).subscheme.Opens, x ∈ O ∧
      (aux_sym_1383.comap (schemeSheafComapDef_11 (schemeDef_289 e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (schemeDef_235 e V).ι).comap
          (B.comap (schemeDef_289 e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((schemeSheafComapDef_11 (schemeDef_289 e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have h_step_8116 : x ∈ ⇑(schemeSheafComapDef_11 (schemeDef_289 e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← comap_eq_of_scheme_sheaf_lem_170 e V B Mem] at h_step_8116
    exact h_step_8116
  obtain ⟨O, h_step_30374, hO⟩ := h ((schemeSheafComapDef_11 (schemeDef_289 e V) B).hom.base x) hx'
  refine ⟨schemeDef_235 (schemeSheafComapDef_11 (schemeDef_289 e V) B) O, h_step_30374, ?_⟩
  rw [comap_eq_of_scheme_sheaf_lem_186, comap_eq_of_scheme_sheaf_lem_186, comap_eq_of_scheme_sheaf_lem_153, comap_eq_of_scheme_sheaf_lem_186, hO]

private theorem comap_of_scheme_sheaf_lem_18 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (aux_sym_1383 : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      AuxNs3813 T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (aux_sym_1383.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    AuxNs3813 (B.comap (schemeDef_289 e V).hom).subscheme
      ((B.comap (schemeDef_289 e V).hom).subschemeι ≫ (schemeDef_235 e V).ι ≫ e.hom ≫ p)
      (aux_sym_1383.comap (schemeSheafComapDef_11 (schemeDef_289 e V) B).hom) μ
      (⇑((B.comap (schemeDef_289 e V).hom).subschemeι ≫ (schemeDef_235 e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (schemeDef_235 e V).ι).comap
        (B.comap (schemeDef_289 e V).hom).subschemeι) := by
  have ht := h (B.comap (schemeDef_289 e V).hom).subscheme (schemeSheafComapDef_11 (schemeDef_289 e V) B)
  rw [← comap_eq_of_scheme_sheaf_lem_129_assoc, ← comap_eq_of_scheme_sheaf_lem_170, ← comap_eq_of_scheme_sheaf_lem_153,
    ← comap_eq_of_scheme_sheaf_lem_186] at ht
  exact ht

theorem comap_of_scheme_sheaf_lem_62 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : schemeSheafDef_14 q D) : schemeSheafDef_14 (e.hom ≫ q) (D.comap e.hom) := by
  rw [iff_of_scheme_sheaf_lem_36] at h ⊢
  exact ⟨h.1.comap_of_scheme_sheaf_lem_73 e, comap_of_scheme_sheaf_lem_24 q e D h.2⟩

theorem comap_of_scheme_sheaf_lem_101 {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : schemeSheafDef_14 (U.ι ≫ p) H) :
    schemeSheafDef_14 ((schemeDef_235 e U).ι ≫ e.hom ≫ p) (H.comap (schemeDef_289 e U).hom) := by
  have h' := comap_of_scheme_sheaf_lem_62 (U.ι ≫ p) (schemeDef_289 e U) H h
  rwa [← Category.assoc, ← eq_of_scheme_lem_93, Category.assoc] at h'

theorem comap_of_scheme_sheaf_lem_107 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : AuxNs2963 I) : AuxNs2963 (I.comap f.hom) := by
  rw [iff_of_scheme_sheaf_lem] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact aux_mem_lem_1196 (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [comap_eq_of_scheme_sheaf_lem_32 f I] at hx'
    exact hx'

end SchemeSheafNs16

theorem aux_sym_958 : schemeSheafOptionDef.{u} := by
  intro k inst W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 h_step_22327 h_step_4461 W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [SchemeSheafNs16.comap_eq_of_scheme_sheaf_lem_32 e Z] at h1
    exact h1
  refine AuxNs1066.aux_sym_188
    (fun z' hz' => SchemeSheafNs16.schemeDef_235 e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (schemeDef_289 e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => SchemeSheafNs16.comap_of_scheme_sheaf_lem_101 p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemeSheafNs16.comap_subset_of_scheme_sheaf_lem_6 e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (h_step_3066 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => SchemeSheafNs16.comap_subset_of_scheme_sheaf_lem_6 e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (h_step_11640 (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun aux_sym_1383 => aux_sym_1383.comap (SchemeSheafNs16.schemeSheafComapDef_11
        (schemeDef_289 e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine SchemeSheafNs16.comap_of_scheme_sheaf_lem_71 e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (h_step_55074 (e.hom.base z') (hsupp z' hz') ?_)
    exact SchemeSheafNs16.option_eq_of_scheme_sheaf_lem _ hnone
  · intro z' hz' h_step_16579 heq
    obtain ⟨aux_sym_1383, h_step_15536, rfl⟩ := SchemeSheafNs16.option_comap_eq_of_scheme_lem _ heq
    exact SchemeSheafNs16.comap_of_scheme_sheaf_lem_107 _ aux_sym_1383
      (h_step_53375 (e.hom.base z') (hsupp z' hz') aux_sym_1383 h_step_15536)
  · intro z' hz' h_step_16579 heq x hx
    obtain ⟨aux_sym_1383, h_step_15536, rfl⟩ := SchemeSheafNs16.option_comap_eq_of_scheme_lem _ heq
    exact SchemeSheafNs16.comap_mem_of_scheme_sheaf_lem_5 e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) aux_sym_1383
      (h_step_12252 (e.hom.base z') (hsupp z' hz') aux_sym_1383 h_step_15536) x hx
  · intro z' hz' h_step_16579 heq
    obtain ⟨aux_sym_1383, h_step_15536, rfl⟩ := SchemeSheafNs16.option_comap_eq_of_scheme_lem _ heq
    exact SchemeSheafNs16.comap_of_scheme_sheaf_lem_18 p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) aux_sym_1383
      (h_step_4461 (e.hom.base z') (hsupp z' hz') aux_sym_1383 h_step_15536)

theorem AuxNs3813.comap_of_scheme_sheaf_lem_55 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs3813.comap_of_scheme_sheaf_lem_73 aux_sym_958 e h

theorem AuxNs1066.comap_of_scheme_sheaf_lem_55 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs1066.comap_of_scheme_sheaf_lem_73 aux_sym_958 e h

theorem AuxNs3813.comap_of_scheme_sheaf_lem_39 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs3813.comap_of_scheme_sheaf_lem_70 aux_sym_958 e hp h

theorem AuxNs1066.comap_of_scheme_sheaf_lem_39 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs1066.comap_of_scheme_sheaf_lem_70 aux_sym_958 e hp h

end AuxNs6572

end
