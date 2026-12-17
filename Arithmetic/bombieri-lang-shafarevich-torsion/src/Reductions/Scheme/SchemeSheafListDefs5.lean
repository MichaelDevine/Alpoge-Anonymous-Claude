import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

structure AuxNs3914 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] : Type (u + 1) where
  aux_sym_2645 : Scheme.{u}
  aux_sym_4708 : aux_sym_2645 ⟶ Spec (CommRingCat.of k)
  fld_1579 : AlgebraicGeometry.IsAffine aux_sym_2645
  fld_1095 : AlgebraicGeometry.Smooth aux_sym_4708
  fld_1483 : AlgebraicGeometry.LocallyOfFiniteType aux_sym_4708
  fld_2624 : AlgebraicGeometry.QuasiCompact aux_sym_4708
  emb : Y ⟶ aux_sym_2645
  fld_441 : AlgebraicGeometry.IsClosedImmersion emb
  fld_301 : emb ≫ aux_sym_4708 = aux_sym_9633
  aux_sym_5623 : AuxStruct71 aux_sym_2645

namespace AuxNs3914

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

instance h_step_45484 (T : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.IsAffine T.aux_sym_2645 := T.fld_1579

instance h_step_17763 (T : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.Smooth T.aux_sym_4708 := T.fld_1095

instance h_step_50418 (T : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_4708 :=
  T.fld_1483

instance h_step_35569 (T : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.QuasiCompact T.aux_sym_4708 := T.fld_2624

instance h_step_6441 (T : AuxNs3914 k Y aux_sym_9633) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.fld_441

variable (T : AuxNs3914 k Y aux_sym_9633)

abbrev aux_sym_272 : ℕ := T.aux_sym_5623.length

abbrev aux_sym_217 (i : ℕ) : Scheme.{u} := T.aux_sym_5623.auxDef_136 i

abbrev aux_sym_771 (i : ℕ) : T.aux_sym_217 (i + 1) ⟶ T.aux_sym_217 i := T.aux_sym_5623.aux_sym_1013 i

abbrev sheafDef_18 (i : ℕ) : (T.aux_sym_217 i).IdealSheafData := T.aux_sym_5623.center i

def schemeSheafDef_64 (i : ℕ) : (T.aux_sym_217 i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.aux_sym_217 j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.aux_sym_5623.isoZero.inv))
    (fun j ih => schemeSheafDef_9 (T.aux_sym_771 j) (T.sheafDef_18 j) ih) i

@[simp] theorem scheme_eq_lem_71 :
    T.schemeSheafDef_64 0 = Scheme.Hom.ker (T.emb ≫ T.aux_sym_5623.isoZero.inv) := rfl

@[simp] theorem aux_lem_19058 (i : ℕ) :
    T.schemeSheafDef_64 (i + 1) =
      schemeSheafDef_9 (T.aux_sym_771 i) (T.sheafDef_18 i) (T.schemeSheafDef_64 i) := rfl

abbrev schemeDef_270 (i : ℕ) : Scheme.{u} := (T.schemeSheafDef_64 i).subscheme

abbrev auxDef_6486 (i : ℕ) : T.schemeDef_270 i ⟶ T.aux_sym_217 i := (T.schemeSheafDef_64 i).subschemeι

theorem comap_le_lem_4 (i : ℕ) :
    (T.schemeSheafDef_64 i).comap (T.aux_sym_771 i) ≤ T.schemeSheafDef_64 (i + 1) :=
  comap_le_of_scheme_sheaf_lem_13 _ _ _

theorem aux_eq_lem_2408 (i : ℕ) :
    ∃ f : T.schemeDef_270 (i + 1) ⟶ T.schemeDef_270 i,
      f ≫ T.auxDef_6486 i = T.auxDef_6486 (i + 1) ≫ T.aux_sym_771 i := by
  have hle : T.schemeSheafDef_64 i ≤ (T.schemeSheafDef_64 (i + 1)).map (T.aux_sym_771 i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.comap_le_lem_4 i)
  exact ⟨(T.schemeSheafDef_64 (i + 1)).subschemeMap (T.schemeSheafDef_64 i) (T.aux_sym_771 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.schemeSheafDef_64 (i + 1)) (T.schemeSheafDef_64 i)
      (T.aux_sym_771 i) hle⟩

def auxDef_9120 (i : ℕ) : T.schemeDef_270 (i + 1) ⟶ T.schemeDef_270 i := (T.aux_eq_lem_2408 i).choose

theorem aux_eq_lem_12530 (i : ℕ) :
    T.auxDef_9120 i ≫ T.auxDef_6486 i = T.auxDef_6486 (i + 1) ≫ T.aux_sym_771 i :=
  (T.aux_eq_lem_2408 i).choose_spec

def auxDef_7070 (i : ℕ) : Set (Set ↥(T.schemeDef_270 i)) :=
  {C | C ∈ irreducibleComponents ↥(T.schemeDef_270 i) ∧
    (T.auxDef_6486 i).base '' C ⊆ ((T.sheafDef_18 i).support : Set ↥(T.aux_sym_217 i))}

theorem aux_iff_lem_1941 (i : ℕ) (C : Set ↥(T.schemeDef_270 i)) :
    C ∈ T.auxDef_7070 i ↔
      C ∈ irreducibleComponents ↥(T.schemeDef_270 i) ∧
        (T.auxDef_6486 i).base '' C ⊆ ((T.sheafDef_18 i).support : Set ↥(T.aux_sym_217 i)) := Iff.rfl

def iUnionDef_7 (i : ℕ) : Set ↥(T.schemeDef_270 i) := ⋃₀ (T.auxDef_7070 i)

theorem i_union_eq_lem_14 (i : ℕ) : T.iUnionDef_7 i = ⋃₀ (T.auxDef_7070 i) := rfl

theorem aux_lem_21719 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.schemeDef_270 i)] :
    IsClosed (T.iUnionDef_7 i) := by
  have h_step_7875 : (irreducibleComponents ↥(T.schemeDef_270 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.auxDef_7070 i ⊆ irreducibleComponents ↥(T.schemeDef_270 i) :=
    fun C hC => ((T.aux_iff_lem_1941 i C).mp hC).1
  have hfin : (T.auxDef_7070 i).Finite := h_step_7875.subset hsub
  rw [T.i_union_eq_lem_14 i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def auxDef_5344 (i : ℕ) : TopologicalSpace.Closeds ↥(T.schemeDef_270 i) :=
  ⟨closure (T.iUnionDef_7 i), isClosed_closure⟩

theorem aux_eq_lem_3259 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.schemeDef_270 i)] :
    (T.auxDef_5344 i : Set ↥(T.schemeDef_270 i)) = T.iUnionDef_7 i := by
  show closure (T.iUnionDef_7 i) = T.iUnionDef_7 i
  exact (T.aux_lem_21719 i).closure_eq

def schemeSheafDef_60 (i : ℕ) : (T.schemeDef_270 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.auxDef_5344 i)

theorem scheme_sheaf_eq_lem_20 (i : ℕ) :
    T.schemeSheafDef_60 i = Scheme.IdealSheafData.vanishingIdeal (T.auxDef_5344 i) := rfl

abbrev schemeDef_137 (i : ℕ) : Scheme.{u} := (T.schemeSheafDef_60 i).subscheme

abbrev auxDef_10336 (i : ℕ) : T.schemeDef_137 i ⟶ T.schemeDef_270 i := (T.schemeSheafDef_60 i).subschemeι

def auxDef_12812 (i : ℕ) : (T.schemeDef_270 i).Opens := (T.auxDef_5344 i).compl

theorem aux_lem_20183 (i : ℕ) :
    ((T.auxDef_12812 i : (T.schemeDef_270 i).Opens) : Set ↥(T.schemeDef_270 i)) =
      (T.auxDef_5344 i : Set ↥(T.schemeDef_270 i))ᶜ := rfl

def sheafComapDef_4 (i : ℕ) : (T.schemeDef_270 i).IdealSheafData :=
  (T.sheafDef_18 i).comap (T.auxDef_6486 i)

theorem comap_eq_lem_53 (i : ℕ) :
    T.sheafComapDef_4 i = (T.sheafDef_18 i).comap (T.auxDef_6486 i) := rfl

def schemeSheafComapDef_16 (i : ℕ) : (T.schemeDef_270 i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.sheafComapDef_4 i).comap (T.auxDef_12812 i).ι).subschemeι ≫ (T.auxDef_12812 i).ι)

theorem scheme_comap_lem (i : ℕ) :
    T.schemeSheafComapDef_16 i =
      Scheme.Hom.ker
        (((T.sheafComapDef_4 i).comap (T.auxDef_12812 i).ι).subschemeι ≫
          (T.auxDef_12812 i).ι) := rfl

def schemeDef_44 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.schemeDef_137 j) i

@[simp] theorem scheme_eq_lem_93 : T.schemeDef_44 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem aux_eq_lem_15760 (i : ℕ) :
    T.schemeDef_44 (i + 1) = (T.schemeDef_44 i ⨿ T.schemeDef_137 i) := rfl

abbrev schemeDef_216 (i : ℕ) : Scheme.{u} := T.schemeDef_270 i ⨿ T.schemeDef_44 i

def aux_sym_275 (i : ℕ) : T.schemeDef_216 (i + 1) ⟶ T.schemeDef_216 i :=
  coprod.desc (T.auxDef_9120 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
        (T.auxDef_10336 i ≫ coprod.inl) :
      T.schemeDef_44 i ⨿ T.schemeDef_137 i ⟶ T.schemeDef_216 i)

theorem aux_lem_14829 (i : ℕ) :
    (coprod.inl : T.schemeDef_270 (i + 1) ⟶ T.schemeDef_216 (i + 1)) ≫ T.aux_sym_275 i =
      T.auxDef_9120 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i) := by
  exact coprod.inl_desc (T.auxDef_9120 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i))
    (coprod.desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
      (T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)) :
      T.schemeDef_44 i ⨿ T.schemeDef_137 i ⟶ T.schemeDef_216 i)

theorem aux_lem_9839 (i : ℕ) :
    (coprod.inl : T.schemeDef_44 i ⟶ T.schemeDef_44 (i + 1)) ≫
        (coprod.inr : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 (i + 1)) ≫ T.aux_sym_275 i =
      (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i) := by
  have h : (coprod.inr : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 (i + 1)) ≫ T.aux_sym_275 i =
      (coprod.desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
          (T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)) :
        T.schemeDef_44 i ⨿ T.schemeDef_137 i ⟶ T.schemeDef_216 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 i =>
        (coprod.inl : T.schemeDef_44 i ⟶ T.schemeDef_44 (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
      (T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)))

theorem aux_lem_11978 (i : ℕ) :
    (coprod.inr : T.schemeDef_137 i ⟶ T.schemeDef_44 (i + 1)) ≫
        (coprod.inr : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 (i + 1)) ≫ T.aux_sym_275 i =
      T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i) := by
  have h1 : (coprod.inr : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 (i + 1)) ≫ T.aux_sym_275 i =
      (coprod.desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
          (T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)) :
        T.schemeDef_44 i ⨿ T.schemeDef_137 i ⟶ T.schemeDef_216 i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.schemeDef_137 i ⟶ T.schemeDef_44 i ⨿ T.schemeDef_137 i) ≫
      (coprod.desc (coprod.inr : T.schemeDef_44 i ⟶ T.schemeDef_216 i)
          (T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)) :
        T.schemeDef_44 i ⨿ T.schemeDef_137 i ⟶ T.schemeDef_216 i) =
      T.auxDef_10336 i ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.schemeDef_44 (i + 1) ⟶ T.schemeDef_216 i =>
        (coprod.inr : T.schemeDef_137 i ⟶ T.schemeDef_44 (i + 1)) ≫ f) h1)
    h2

def aux_sym_4984 (i : ℕ) : (T.schemeDef_216 i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.schemeSheafComapDef_16 i).subschemeι ≫ (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i))

theorem scheme_lem_67 (i : ℕ) :
    T.aux_sym_4984 i =
      Scheme.Hom.ker
        ((T.schemeSheafComapDef_16 i).subschemeι ≫
          (coprod.inl : T.schemeDef_270 i ⟶ T.schemeDef_216 i)) := rfl

private theorem scheme_eq_lem_95 {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem eq_of_scheme_lem_364 {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem aux_eq_lem_11914 :
    ∃ e : T.schemeDef_216 0 ≅ Y,
      (coprod.inl : T.schemeDef_270 0 ⟶ T.schemeDef_216 0) ≫ e.hom ≫
          (T.emb ≫ T.aux_sym_5623.isoZero.inv) = T.auxDef_6486 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.aux_sym_5623.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := scheme_eq_lem_95
    (T.emb ≫ T.aux_sym_5623.isoZero.inv)
  have hB : IsInitial (T.schemeDef_44 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    eq_of_scheme_lem_364 (A := T.schemeDef_270 0) (B := T.schemeDef_44 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.aux_sym_5623.isoZero.inv)) he

def auxDef_9786 : T.schemeDef_216 0 ≅ Y := T.aux_eq_lem_11914.choose

theorem aux_eq_lem_14300 :
    (coprod.inl : T.schemeDef_270 0 ⟶ T.schemeDef_216 0) ≫ T.auxDef_9786.hom ≫
        (T.emb ≫ T.aux_sym_5623.isoZero.inv) = T.auxDef_6486 0 :=
  T.aux_eq_lem_11914.choose_spec

def schemeDef_219 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.aux_sym_275 i).op)).leftOp

theorem aux_eq_lem_13098 (i : ℕ) : T.schemeDef_219.obj (Opposite.op i) = T.schemeDef_216 i := rfl

theorem aux_eq_lem_7515 (i : ℕ) :
    T.schemeDef_219.map (homOfLE (Nat.le_succ i)).op = T.aux_sym_275 i := by
  show ((Functor.ofSequence (fun j => (T.aux_sym_275 j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.aux_sym_275 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def auxDef_5065 : Prop :=
  ∀ i, i < T.aux_sym_272 → AuxNs5124 (T.schemeDef_219.map (homOfLE (Nat.le_succ i)).op) (T.aux_sym_4984 i)

def auxDef_5174 (h : T.auxDef_5065) : AuxStruct71 Y where
  length := T.aux_sym_272
  aux_sym_8097 := T.schemeDef_219
  isoZero := T.auxDef_9786
  center := T.aux_sym_4984
  fld_1324 := h

@[simp] theorem aux_eq_lem_11673 (h : T.auxDef_5065) : (T.auxDef_5174 h).length = T.aux_sym_272 := rfl

@[simp] theorem aux_eq_lem_1798 (h : T.auxDef_5065) : (T.auxDef_5174 h).aux_sym_8097 = T.schemeDef_219 := rfl

theorem aux_eq_lem_6261 (h : T.auxDef_5065) : (T.auxDef_5174 h).isoZero = T.auxDef_9786 := rfl

@[simp] theorem aux_eq_lem_5236 (h : T.auxDef_5065) (i : ℕ) :
    (T.auxDef_5174 h).center i = T.aux_sym_4984 i := rfl

def auxDef_2053 (h : T.auxDef_5065) : AuxStruct71 Y := (T.auxDef_5174 h).aux_decl_619

end AuxNs3914

private theorem aux_lem_5481 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (schemeDef_189 k (ULift.{u} (Fin n))) := by
  unfold schemeDef_189
  infer_instance

private theorem aux_lem_10295 (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (schemeDef_189 k (ULift.{u} (Fin n))) := by
  unfold schemeDef_189
  infer_instance

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

def auxDef_5775 (S : AuxNs2614 k Y aux_sym_9633) : AuxNs3914 k Y aux_sym_9633 where
  aux_sym_2645 := S.aux_sym_2645
  aux_sym_4708 := S.aux_sym_4708
  fld_1579 := inferInstance
  fld_1095 := S.fld_165
  fld_1483 := aux_lem_5481 k S.dim
  fld_2624 := aux_lem_10295 k S.dim
  emb := S.emb
  fld_441 := S.fld_1424
  fld_301 := S.fld_301
  aux_sym_5623 := S.aux_sym_5623

theorem aux_eq_lem_2117 (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_5775.aux_sym_2645 = S.aux_sym_2645 := rfl

theorem aux_eq_lem_14244 (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_5775.emb = S.emb := rfl

theorem aux_lem_33061 (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_5775.aux_sym_5623 = S.aux_sym_5623 := rfl

theorem aux_eq_lem_7829 (S : AuxNs2614 k Y aux_sym_9633) (i : ℕ) :
    S.auxDef_5775.aux_sym_217 i = S.aux_sym_217 i := rfl

theorem aux_eq_lem_13271 (S : AuxNs2614 k Y aux_sym_9633) (i : ℕ) :
    S.auxDef_5775.schemeSheafDef_64 i = S.schemeSheafDef_64 i := rfl

theorem aux_iff_lem_1032 (S : AuxNs2614 k Y aux_sym_9633) :
    S.auxDef_5775.auxDef_5065 ↔ S.auxDef_5065 := Iff.rfl

theorem aux_eq_lem_16579 (S : AuxNs2614 k Y aux_sym_9633) (h : S.auxDef_5065) :
    S.auxDef_5775.auxDef_5174 ((aux_iff_lem_1032 S).mpr h) = S.auxDef_5174 h := rfl

theorem aux_eq_lem_13939 (S : AuxNs2614 k Y aux_sym_9633) (h : S.auxDef_5065) :
    S.auxDef_5775.auxDef_2053 ((aux_iff_lem_1032 S).mpr h) = S.auxDef_2053 h := by
  show (S.auxDef_5775.auxDef_5174 ((aux_iff_lem_1032 S).mpr h)).aux_decl_619
      = (S.auxDef_5174 h).aux_decl_619
  exact congrArg AuxStruct71.aux_decl_619 (aux_eq_lem_16579 S h)

end AuxNs2614

namespace AuxNs5119

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

def auxDef_5775 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) : AuxNs3914 k Y aux_sym_9633 where
  aux_sym_2645 := D.aux_sym_2645
  aux_sym_4708 := D.aux_sym_4708
  fld_1579 := D.fld_1579
  fld_1095 := D.fld_1095
  fld_1483 := D.fld_1483
  fld_2624 := D.fld_2624
  emb := D.emb
  fld_441 := D.fld_441
  fld_301 := D.comp_eq
  aux_sym_5623 :=
    (A k D.aux_sym_2645 D.aux_sym_4708 (Scheme.Hom.ker D.emb) D.fld_1829
      ([] : List D.aux_sym_2645.IdealSheafData) D.sheaf_list_fld).toAuxStruct71

theorem aux_eq_lem_2117 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    (D.auxDef_5775 A).aux_sym_2645 = D.aux_sym_2645 := rfl

theorem aux_eq_lem_14244 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    (D.auxDef_5775 A).emb = D.emb := rfl

theorem aux_lem_33061 (D : AuxNs5119 k Y aux_sym_9633) (A : schemeSheafListDef_50.{u}) :
    (D.auxDef_5775 A).aux_sym_5623 =
      (A k D.aux_sym_2645 D.aux_sym_4708 (Scheme.Hom.ker D.emb) D.fld_1829
        ([] : List D.aux_sym_2645.IdealSheafData) D.sheaf_list_fld).toAuxStruct71 := rfl

end AuxNs5119

def schemeDef_197 (A : schemeSheafListDef_50.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AuxNs5119 k Y aux_sym_9633),
    (D.auxDef_5775 A).auxDef_5065

def auxDef_4747 (A : schemeSheafListDef_50.{u}) (h : schemeDef_197 A) : AuxNs6100.{u} := by
  intro k _ _ Y aux_sym_9633 _ _ _ _ D
  exact (D.auxDef_5775 A).auxDef_2053 (h k Y aux_sym_9633 D)

theorem eq_of_scheme_lem_419 (A : schemeSheafListDef_50.{u}) (h : schemeDef_197 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : AuxNs5119 k Y aux_sym_9633) :
    auxDef_4747 A h k Y aux_sym_9633 D = (D.auxDef_5775 A).auxDef_2053 (h k Y aux_sym_9633 D) := rfl

def schemeDef_202 (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] :
    AuxNs5119 k Y aux_sym_9633 where
  aux_sym_2645 := schemeDef_223 k (ULift.{u} (Fin (h_step_13798 k Y aux_sym_9633).choose))
  aux_sym_4708 := schemeDef_189 k (ULift.{u} (Fin (h_step_13798 k Y aux_sym_9633).choose))
  emb := (h_step_13798 k Y aux_sym_9633).choose_spec.choose
  fld_1579 := inferInstance
  fld_1095 := aux_sym_4595 k ((h_step_13798 k Y aux_sym_9633).choose)
  fld_1483 :=
    aux_lem_5481 k ((h_step_13798 k Y aux_sym_9633).choose)
  fld_2624 :=
    aux_lem_10295 k ((h_step_13798 k Y aux_sym_9633).choose)
  fld_441 := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.1
  fld_1829 := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.2.1
  comp_eq := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.2.2
  sheaf_list_fld := h_step_52795 k ((h_step_13798 k Y aux_sym_9633).choose)

theorem of_scheme_lem_416 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] :
    (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A =
      (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 := rfl

def auxDef_3706 (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) :
    schemeDef_290.{u} := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633

theorem eq_of_scheme_lem_251 (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    auxDef_3706 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 = schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633 := rfl

theorem of_scheme_lem_419 (A : schemeSheafListDef_50.{u}) (h : schemeDef_197 A)
    (h_step_13798 : schemeDef_284.{u}) (h_step_52795 : sheafListDef_8.{u})
    (aux_sym_4595 : auxDef_9415.{u}) (hw : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    auxDef_4747 A h k Y aux_sym_9633 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633) =
      auxDef_1544 A h_step_13798 h_step_52795 aux_sym_4595 hw k Y aux_sym_9633 := by
  have hT := of_scheme_lem_416 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633
  have key : ∀ (T₁ T₂ : AuxNs3914 k Y aux_sym_9633), T₁ = T₂ →
      ∀ (h₁ : T₁.auxDef_5065) (h₂ : T₂.auxDef_5065),
        T₁.auxDef_2053 h₁ = T₂.auxDef_2053 h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc auxDef_4747 A h k Y aux_sym_9633 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
      = ((schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775 A).auxDef_2053
          (h k Y aux_sym_9633 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)) :=
        eq_of_scheme_lem_419 A h k Y aux_sym_9633 (schemeDef_202 h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
    _ = ((AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5775).auxDef_2053
          ((AuxNs2614.aux_iff_lem_1032
            (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)).mpr (hw k Y aux_sym_9633)) :=
        key _ _ hT _ _
    _ = (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_2053 (hw k Y aux_sym_9633) :=
        AuxNs2614.aux_eq_lem_13939 (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633)
          (hw k Y aux_sym_9633)
    _ = auxDef_1544 A h_step_13798 h_step_52795 aux_sym_4595 hw k Y aux_sym_9633 := rfl

end AuxNs6572

end
