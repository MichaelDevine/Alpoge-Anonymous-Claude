import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs24

private theorem scheme_lem_17
    {P' X' Y' Z' : Scheme.{u}} {p₁ : P' ⟶ X'} {p₂ : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (hsq : IsPullback p₁ p₂ f' g') (hg : IsOpenImmersion g') : IsOpenImmersion p₁ :=
  MorphismProperty.of_isPullback hsq.flip hg

theorem of_scheme_lem_232 {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hsq : IsPullback fst snd f g)
    (hg : AuxNs2242.AuxNs6761 g) :
    AuxNs2242.AuxNs6761 fst := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (snd.base x)
  refine ⟨_, ?_, scheme_lem_17
    ((isPullback_morphismRestrict snd U).flip.paste_horiz hsq) hU⟩
  exact hxU

abbrev schemeDef_264 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) : Scheme.{u} :=
  (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i : T.scheme.Opens) : Scheme.{u})

abbrev schemeDef_98 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    schemeDef_264 T aux_sym_6589 i ⟶ (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme :=
  Sigma.ι (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
    (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 j : T.scheme.Opens) : Scheme.{u})) i

theorem scheme_lem_68 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    IsOpenImmersion (schemeDef_98 T aux_sym_6589 i) := by
  have h : IsOpenImmersion (Sigma.ι (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
      (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 j : T.scheme.Opens) : Scheme.{u})) i) :=
    inferInstance
  exact h

instance h_step_3934 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    IsOpenImmersion (schemeDef_98 T aux_sym_6589 i) :=
  scheme_lem_68 T aux_sym_6589 i

abbrev auxDef_1624 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme.Opens :=
  (schemeDef_98 T aux_sym_6589 i).opensRange

abbrev schemeDef_168 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) : Scheme.{u} :=
  ((auxDef_1624 T aux_sym_6589 i : (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme.Opens) : Scheme.{u})

theorem aux_eq_lem_16172 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    Set.range (schemeDef_98 T aux_sym_6589 i).base = Set.range (auxDef_1624 T aux_sym_6589 i).ι.base :=
  ((auxDef_1624 T aux_sym_6589 i).range_ι).symm

def schemeDef_23 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    schemeDef_264 T aux_sym_6589 i ≅ schemeDef_168 T aux_sym_6589 i :=
  IsOpenImmersion.isoOfRangeEq (schemeDef_98 T aux_sym_6589 i) (auxDef_1624 T aux_sym_6589 i).ι (aux_eq_lem_16172 T aux_sym_6589 i)

theorem aux_eq_lem_4269 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (schemeDef_23 T aux_sym_6589 i).hom ≫ (auxDef_1624 T aux_sym_6589 i).ι = schemeDef_98 T aux_sym_6589 i :=
  IsOpenImmersion.lift_fac (auxDef_1624 T aux_sym_6589 i).ι (schemeDef_98 T aux_sym_6589 i)
    (le_of_eq (aux_eq_lem_16172 T aux_sym_6589 i))

theorem aux_mem_lem_129 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (x : ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme) :
    ∃ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx, x ∈ auxDef_1624 T aux_sym_6589 i := by
  obtain ⟨⟨i, y⟩, hy⟩ := (AlgebraicGeometry.sigmaMk
    (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
      (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 j : T.scheme.Opens) : Scheme.{u}))).surjective x
  refine ⟨i, ?_⟩
  show x ∈ Set.range (Sigma.ι (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
    (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 j : T.scheme.Opens) : Scheme.{u})) i).base
  refine ⟨y, ?_⟩
  rw [← hy]
  simp

private theorem aux_eq_lem_8147 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (schemeDef_23 T aux_sym_6589 i).inv ≫ schemeDef_98 T aux_sym_6589 i = (auxDef_1624 T aux_sym_6589 i).ι := by
  apply AlgebraicGeometry.IsOpenImmersion.lift_fac

private theorem aux_lem_17884 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    schemeDef_98 T aux_sym_6589 i ≫ AuxNs3509.auxDef_11962 T aux_sym_6589 =
      ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι := by
  rw [AuxNs3509.aux_eq_lem_11321]
  exact eq_of_scheme_lem_139 T.scheme (AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i

theorem aux_lem_28814 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589 =
      (schemeDef_23 T aux_sym_6589 i).inv ≫ ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι := by
  have h := aux_eq_lem_8147 T aux_sym_6589 i
  calc (auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589
      = ((schemeDef_23 T aux_sym_6589 i).inv ≫ schemeDef_98 T aux_sym_6589 i) ≫ AuxNs3509.auxDef_11962 T aux_sym_6589 := by rw [h]
    _ = (schemeDef_23 T aux_sym_6589 i).inv ≫ (schemeDef_98 T aux_sym_6589 i ≫ AuxNs3509.auxDef_11962 T aux_sym_6589) :=
        Category.assoc _ _ _
    _ = (schemeDef_23 T aux_sym_6589 i).inv ≫ ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι := by
        rw [aux_lem_17884 T aux_sym_6589 i]

theorem comap_eq_of_sheaf_lem_6 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx)
    (J : (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme.IdealSheafData) :
    schemeSheafComapDef_13 J (auxDef_1624 T aux_sym_6589 i) = (J.comap (schemeDef_98 T aux_sym_6589 i)).comap (schemeDef_23 T aux_sym_6589 i).inv := by
  simp only [comap_eq_of_scheme_sheaf_lem_196, ← aux_eq_lem_8147 T aux_sym_6589 i,
    Scheme.IdealSheafData.comap_comp]

theorem aux_lem_6591 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs2242.AuxNs6761 (AuxNs3509.auxDef_11962 T aux_sym_6589) := by
  intro x
  obtain ⟨i, hxi⟩ := aux_mem_lem_129 T aux_sym_6589 x
  have hψ : IsOpenImmersion ((auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589) := by
    rw [aux_lem_28814 T aux_sym_6589 i]
    infer_instance
  refine ⟨auxDef_1624 T aux_sym_6589 i, hxi, ?_⟩
  exact hψ

private theorem aux_lem_30295 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i) n) :
    ((schemeDef_23 T aux_sym_6589 i).inv ≫ c.map) ≫ schemeDef_107 T.base n =
      (auxDef_1624 T aux_sym_6589 i).ι ≫ (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) := by
  have h1 : c.map ≫ schemeDef_107 T.base n =
      ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι ≫ T.aux_sym_535 := c.fld_2632
  have h2 := aux_lem_28814 T aux_sym_6589 i
  calc ((schemeDef_23 T aux_sym_6589 i).inv ≫ c.map) ≫ schemeDef_107 T.base n
      = (schemeDef_23 T aux_sym_6589 i).inv ≫ (c.map ≫ schemeDef_107 T.base n) := Category.assoc _ _ _
    _ = (schemeDef_23 T aux_sym_6589 i).inv ≫ (((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι ≫ T.aux_sym_535) := by
        rw [h1]
    _ = ((schemeDef_23 T aux_sym_6589 i).inv ≫ ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι) ≫ T.aux_sym_535 :=
        (Category.assoc _ _ _).symm
    _ = ((auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589) ≫ T.aux_sym_535 := by rw [h2]
    _ = (auxDef_1624 T aux_sym_6589 i).ι ≫ (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) :=
        Category.assoc _ _ _

private theorem aux_lem_17951 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i) n) :
    AlgebraicGeometry.Etale ((schemeDef_23 T aux_sym_6589 i).inv ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.fld_2378
  have : IsIso (schemeDef_23 T aux_sym_6589 i).inv := inferInstance
  have : IsOpenImmersion (schemeDef_23 T aux_sym_6589 i).inv := inferInstance
  have : AlgebraicGeometry.Etale (schemeDef_23 T aux_sym_6589 i).inv := inferInstance
  infer_instance

def auxDef_9175 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i) n) :
    AuxNs4495 (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) (auxDef_1624 T aux_sym_6589 i) n where
  map := (schemeDef_23 T aux_sym_6589 i).inv ≫ c.map
  fld_2632 := aux_lem_30295 T aux_sym_6589 i c
  fld_2378 := aux_lem_17951 T aux_sym_6589 i c

theorem comap_eq_of_finset_lem_4 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) {n : ℕ}
    (c : AuxNs4495 T.aux_sym_535 ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i) n)
    (S : Finset (Fin n)) :
    (auxDef_9175 T aux_sym_6589 i c).finsetDef_119 S = (c.finsetDef_119 S).comap (schemeDef_23 T aux_sym_6589 i).inv := by
  have key : (schemeSheafIdealDef T.base n S).comap ((schemeDef_23 T aux_sym_6589 i).inv ≫ c.map)
      = ((schemeSheafIdealDef T.base n S).comap c.map).comap (schemeDef_23 T aux_sym_6589 i).inv := by
    rw [Scheme.IdealSheafData.comap_comp]
  have h1 : (auxDef_9175 T aux_sym_6589 i c).finsetDef_119 S
      = (schemeSheafIdealDef T.base n S).comap ((schemeDef_23 T aux_sym_6589 i).inv ≫ c.map) :=
    AuxNs4495.comap_eq_of_scheme_finset_lem_2 (auxDef_9175 T aux_sym_6589 i c) S
  have h2 : (c.finsetDef_119 S).comap (schemeDef_23 T aux_sym_6589 i).inv
      = ((schemeSheafIdealDef T.base n S).comap c.map).comap (schemeDef_23 T aux_sym_6589 i).inv :=
    congrArg (fun J => J.comap (schemeDef_23 T aux_sym_6589 i).inv) (AuxNs4495.comap_eq_of_scheme_finset_lem_2 c S)
  exact h1.trans (key.trans h2.symm)

private theorem compact_of_scheme_lem_2 {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f

private theorem scheme_sheaf_eq_lem_17 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (h : ∀ x : ↥T.scheme,
      aux_sym_9990 (AuxNs3509.auxDef_710 T aux_sym_6589) x ≤ ((AuxNs3509.auxDef_11811 T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (aux_sym_2398 (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : AuxNs4495 T.aux_sym_535 V n) (j : Fin n),
            J = c.finsetDef_119 {j} ∧
              AuxNs2495.sheafDef_23 T.base T.aux_sym_535
                (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T) c j) := by
  classical
  have := aux_sym_6589.charZero
  have := aux_sym_6589.smooth
  have hm : 1 ≤ AuxNs3509.auxDef_11811 T := aux_le_lem_7100 T.mult
  by_cases hx : x ∈ aux_sym_2398 (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)
  · have h_step_26621 : aux_sym_9990 (AuxNs3509.auxDef_710 T aux_sym_6589) x
        = ((AuxNs3509.auxDef_11811 T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((iff_of_sheaf_lem_16 _ _ _).1 hx)
    obtain ⟨V, h_step_24819, hxV, n, c, j, aux_sym_2239, -⟩ :=
      local_ring_mem_of_sheaf_lem T.base T.aux_sym_535 (AuxNs3509.auxDef_710 T aux_sym_6589) hm x h_step_26621
    exact ⟨V, c.finsetDef_119 {j}, hxV, h_step_24819, Or.inr ⟨n, c, j, rfl, aux_sym_2239⟩⟩
  · have aux_sym_446 : IsClosed
        (aux_sym_2398 (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)) :=
      of_scheme_sheaf_lem_9 T.base T.aux_sym_535 _ _
    obtain ⟨V, n, hxV, hVW, h_step_24819, -⟩ :=
      le_of_scheme_lem_46 T.aux_sym_535 x
        ⟨(aux_sym_2398 (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))ᶜ,
          aux_sym_446.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, h_step_24819, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS

theorem aux_exists_lem_262 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h : ∀ x : ↥T.scheme,
      aux_sym_9990 (AuxNs3509.auxDef_710 T aux_sym_6589) x ≤ ((AuxNs3509.auxDef_11811 T : ℕ) : ℕ∞)) :
    ∃ D : AuxNs2495.AuxNs2538 T,
      AuxNs2495.SheafISupStruct T D aux_sym_6589.fld_2769 (AuxNs3509.auxDef_710 T aux_sym_6589)
        (AuxNs3509.auxDef_11811 T) := by
  classical
  have := aux_sym_6589.fld_2769
  have : CompactSpace ↥T.scheme := compact_of_scheme_lem_2 T.aux_sym_535 aux_sym_6589.fld_16
  choose V J hxV h_step_24819 h_step_20294 using scheme_sheaf_eq_lem_17 T aux_sym_6589 h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            fld_2376 := inferInstance,
            fld_601 := fun i => V i.1,
            aux_sym_1279 := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => h_step_24819 i.1
  · exact fun i => h_step_20294 i.1

def auxDef_7150 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) : AuxNs6492.{u} where
  base := T.base
  scheme := T.scheme
  aux_sym_535 := T.aux_sym_535
  ideal := AuxNs3509.auxDef_710 T aux_sym_6589
  mult := AuxNs3509.auxDef_11811 T
  boundary := T.boundary

@[simp] theorem aux_eq_lem_3865 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).base = T.base := rfl

@[simp] theorem aux_eq_lem_12574 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).scheme = T.scheme := rfl

@[simp] theorem aux_eq_lem_14865 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).aux_sym_535 = T.aux_sym_535 := rfl

@[simp] theorem aux_eq_lem_10352 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).ideal = AuxNs3509.auxDef_710 T aux_sym_6589 := rfl

@[simp] theorem aux_eq_lem_3711 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).mult = AuxNs3509.auxDef_11811 T := rfl

@[simp] theorem aux_eq_lem_13611 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    (auxDef_7150 T aux_sym_6589).boundary = T.boundary := rfl

theorem aux_lem_11631 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (hnz : AuxNs2963 (AuxNs3509.auxDef_710 T aux_sym_6589)) :
    (auxDef_7150 T aux_sym_6589).AuxNs91 :=
  { charZero := aux_sym_6589.charZero
    fld_2769 := aux_sym_6589.fld_2769
    fld_1223 := hnz
    one_le_mult := aux_le_lem_7100 T.mult
    fld_16 := aux_sym_6589.fld_16
    smooth := aux_sym_6589.smooth
    aux_sym_2968 := aux_sym_6589.aux_sym_2968 }

theorem aux_lem_23016 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs3509.auxDef_9862 T aux_sym_6589 =
      (auxDef_7150 T aux_sym_6589).aux_sym_1880 (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_134
        (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) (AuxNs3509.auxDef_11962 T aux_sym_6589) :=
  rfl

theorem aux_lem_11619 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)) :
    AlgebraicGeometry.IsAffine (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme :=
  of_scheme_lem_150 T.scheme (AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 h_step_52168.fld_2854

theorem aux_lem_23057 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)) :
    AlgebraicGeometry.QuasiCompact (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) := by
  have : AlgebraicGeometry.IsAffine ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_134) :=
    aux_lem_11619 T aux_sym_6589 h_step_52168
  have : AlgebraicGeometry.IsAffine (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme :=
    aux_lem_11619 T aux_sym_6589 h_step_52168
  have : Subsingleton ↥(AlgebraicGeometry.Spec (CommRingCat.of T.base)) := inferInstance
  constructor
  intro U h_step_3418 h_step_53339
  by_cases h_step_27866 : U = ∅
  · subst h_step_27866
    rw [Set.preimage_empty]
    exact isCompact_empty
  · have h_step_4437 : U = Set.univ := by
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr h_step_27866
      refine Set.eq_univ_of_forall fun z => ?_
      rwa [Subsingleton.elim z u]
    subst h_step_4437
    rw [Set.preimage_univ]
    exact isCompact_univ

theorem aux_lem_16126 (ci : AuxNs6528.AuxNs1972.{u}) (T : AuxNs6492.{u})
    (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (hnz : AuxNs2963 (AuxNs3509.auxDef_710 T aux_sym_6589)) :
    (AuxNs3509.auxDef_9862 T aux_sym_6589).AuxNs91 := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_11962 T aux_sym_6589) :=
    AuxNs3509.aux_lem_11847 T aux_sym_6589
  have hqc : AlgebraicGeometry.QuasiCompact (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) :=
    aux_lem_23057 T aux_sym_6589 h_step_52168
  have key :=
    @AuxNs6528.AuxNs1972.scheme_fld_9 ci (auxDef_7150 T aux_sym_6589)
      (aux_lem_11631 T aux_sym_6589 hnz) (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_134
      (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) (AuxNs3509.auxDef_11962 T aux_sym_6589) aux_sym_4595 hqc rfl
  exact key

private theorem aux_lem_19407 {C : Type u} [TopologicalSpace C] (h : IsEmpty C) :
    IsEmpty (TopologicalSpace.IrreducibleCloseds C) :=
  ⟨fun Z => h.elim Z.2.1.choose⟩

private theorem aux_le_lem_3555 {C B : Type u} [TopologicalSpace C]
    [TopologicalSpace B] (h : IsEmpty C) :
    topologicalKrullDim C ≤ topologicalKrullDim B := by
  have := aux_lem_19407 h
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds C)
      ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds B)
  exact Order.krullDim_le_of_strictMono
    (fun Z : TopologicalSpace.IrreducibleCloseds C => isEmptyElim Z)
    (fun a _ _ => isEmptyElim a)

private theorem aux_ne_lem_184 {B : Type u} [TopologicalSpace B] (b : B) :
    topologicalKrullDim B ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (TopologicalSpace.IrreducibleCloseds B) = ⊥ := hb
  have hE : IsEmpty (TopologicalSpace.IrreducibleCloseds B) := Order.krullDim_eq_bot_iff.mp hb'
  exact hE.elim ⟨closure {b}, isIrreducible_singleton.closure, isClosed_closure⟩

private theorem le_of_scheme_lem_36 {P Q : Scheme.{u}} (f : P ⟶ Q)
    (h : IsOpenImmersion f) : topologicalKrullDim ↥P ≤ topologicalKrullDim ↥Q := by
  have := h
  exact f.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem aux_le_lem_5344 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    topologicalKrullDim
        ↥(↑(auxDef_1624 T aux_sym_6589 i) : Set ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme)
      ≤ topologicalKrullDim ↥T.scheme := by
  have hψ : IsOpenImmersion ((auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589) := by
    rw [aux_lem_28814 T aux_sym_6589 i]
    infer_instance
  exact le_of_scheme_lem_36
    ((auxDef_1624 T aux_sym_6589 i).ι ≫ AuxNs3509.auxDef_11962 T aux_sym_6589) hψ

theorem aux_le_lem_6586 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    schemeDef_59 (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme ≤ T.dim := by
  have hd : topologicalKrullDim ↥T.scheme < ⊤ := aux_sym_6589.aux_lt_lem_893
  by_cases h_step_39840 : IsEmpty ↥T.scheme
  · have hce : IsEmpty ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme :=
      ⟨fun x => h_step_39840.elim ((AuxNs3509.auxDef_11962 T aux_sym_6589).base x)⟩
    exact le_of_scheme_lem_4 _ _
      (aux_le_lem_3555 hce) hd
  · obtain ⟨y⟩ : Nonempty ↥T.scheme := not_isEmpty_iff.mp h_step_39840
    have hbot : topologicalKrullDim ↥T.scheme ≠ ⊥ := aux_ne_lem_184 y
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have h_step_50744 : m ≠ ⊤ := by
      rintro rfl
      rw [WithBot.coe_top] at hm
      rw [← hm] at hd
      exact lt_irrefl _ hd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp h_step_50744
    have h_step_40259 : topologicalKrullDim ↥T.scheme = ((k : ℕ) : WithBot ℕ∞) := by
      rw [← hm, ← hk]
      norm_cast
    refine le_of_scheme_lem_4 _ _ ?_ hd
    rw [h_step_40259]
    refine le_of_i_union_lem_4
      (fun i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
        (↑(auxDef_1624 T aux_sym_6589 i) : Set ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme))
      (fun i => (auxDef_1624 T aux_sym_6589 i).isOpen) ?_ k ?_
    · refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := aux_mem_lem_129 T aux_sym_6589 x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i
      have h_step_19583 := aux_le_lem_5344 T aux_sym_6589 i
      rw [h_step_40259] at h_step_19583
      exact h_step_19583

end SchemeSheafNs24

end AuxNs6572

end
