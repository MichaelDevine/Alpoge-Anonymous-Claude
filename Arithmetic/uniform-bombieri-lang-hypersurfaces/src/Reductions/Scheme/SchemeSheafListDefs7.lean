import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

structure AuxNs2614 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] : Type (u + 1) where
  aux_sym_5981 : schemeSheafListDef_50.{u}
  dim : ℕ
  emb : Y ⟶ schemeDef_223 k (ULift.{u} (Fin dim))
  fld_1424 : AlgebraicGeometry.IsClosedImmersion emb
  scheme_fld_14 : AuxNs2963 (Scheme.Hom.ker emb)
  fld_301 : emb ≫ schemeDef_189 k (ULift.{u} (Fin dim)) = aux_sym_9633
  fld_165 : AlgebraicGeometry.Smooth (schemeDef_189 k (ULift.{u} (Fin dim)))
  fld_1689 : AuxNs918 (schemeDef_189 k (ULift.{u} (Fin dim)))
      ([] : List (schemeDef_223 k (ULift.{u} (Fin dim))).IdealSheafData)

namespace AuxNs2614

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  (S : AuxNs2614 k Y aux_sym_9633)

abbrev aux_sym_2645 : Scheme.{u} := schemeDef_223 k (ULift.{u} (Fin S.dim))

abbrev aux_sym_4708 : S.aux_sym_2645 ⟶ Spec (CommRingCat.of k) :=
  schemeDef_189 k (ULift.{u} (Fin S.dim))

def schemeSheafListDef_5 : AuxNs1599 S.aux_sym_4708 (Scheme.Hom.ker S.emb)
    ([] : List S.aux_sym_2645.IdealSheafData) :=
  haveI := S.fld_165
  S.aux_sym_5981 k S.aux_sym_2645 S.aux_sym_4708 (Scheme.Hom.ker S.emb) S.scheme_fld_14 []
    S.fld_1689

def aux_sym_5623 : AuxStruct71 S.aux_sym_2645 := S.schemeSheafListDef_5.toAuxStruct71

abbrev aux_sym_272 : ℕ := S.aux_sym_5623.length

abbrev aux_sym_217 (i : ℕ) : Scheme.{u} := S.aux_sym_5623.auxDef_136 i

abbrev aux_sym_771 (i : ℕ) : S.aux_sym_217 (i + 1) ⟶ S.aux_sym_217 i := S.aux_sym_5623.aux_sym_1013 i

abbrev sheafDef_18 (i : ℕ) : (S.aux_sym_217 i).IdealSheafData := S.aux_sym_5623.center i

def schemeSheafDef_64 (i : ℕ) : (S.aux_sym_217 i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.aux_sym_217 j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.aux_sym_5623.isoZero.inv))
    (fun j ih => schemeSheafDef_9 (S.aux_sym_771 j) (S.sheafDef_18 j) ih) i

@[simp] theorem scheme_eq_lem_71 :
    S.schemeSheafDef_64 0 = Scheme.Hom.ker (S.emb ≫ S.aux_sym_5623.isoZero.inv) := rfl

@[simp] theorem aux_lem_19058 (i : ℕ) :
    S.schemeSheafDef_64 (i + 1) =
      schemeSheafDef_9 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i) := rfl

abbrev schemeDef_270 (i : ℕ) : Scheme.{u} := (S.schemeSheafDef_64 i).subscheme

abbrev auxDef_6486 (i : ℕ) : S.schemeDef_270 i ⟶ S.aux_sym_217 i := (S.schemeSheafDef_64 i).subschemeι

theorem aux_lem_2318 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.aux_sym_217 i)] :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
  of_scheme_sheaf_lem_38 (S.schemeSheafDef_64 i)

theorem aux_eq_lem_2408 (i : ℕ) :
    ∃ f : S.schemeDef_270 (i + 1) ⟶ S.schemeDef_270 i,
      f ≫ S.auxDef_6486 i = S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i := by
  have hle : S.schemeSheafDef_64 i ≤ (S.schemeSheafDef_64 (i + 1)).map (S.aux_sym_771 i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.schemeSheafDef_64 i) (S.aux_sym_771 i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.aux_sym_771 i)
      (comap_le_of_scheme_sheaf_lem_13 (S.aux_sym_771 i) (S.sheafDef_18 i) (S.schemeSheafDef_64 i))
  exact ⟨(S.schemeSheafDef_64 (i + 1)).subschemeMap (S.schemeSheafDef_64 i) (S.aux_sym_771 i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def auxDef_9120 (i : ℕ) : S.schemeDef_270 (i + 1) ⟶ S.schemeDef_270 i := (S.aux_eq_lem_2408 i).choose

theorem aux_eq_lem_12530 (i : ℕ) :
    S.auxDef_9120 i ≫ S.auxDef_6486 i = S.auxDef_6486 (i + 1) ≫ S.aux_sym_771 i :=
  (S.aux_eq_lem_2408 i).choose_spec

def auxDef_7070 (i : ℕ) : Set (Set ↥(S.schemeDef_270 i)) :=
  {C | C ∈ irreducibleComponents ↥(S.schemeDef_270 i) ∧
    (S.auxDef_6486 i).base '' C ⊆ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))}

theorem aux_iff_lem_1941 (i : ℕ) (C : Set ↥(S.schemeDef_270 i)) :
    C ∈ S.auxDef_7070 i ↔
      C ∈ irreducibleComponents ↥(S.schemeDef_270 i) ∧
        (S.auxDef_6486 i).base '' C ⊆ ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := Iff.rfl

def iUnionDef_7 (i : ℕ) : Set ↥(S.schemeDef_270 i) := ⋃₀ (S.auxDef_7070 i)

theorem i_union_eq_lem_14 (i : ℕ) : S.iUnionDef_7 i = ⋃₀ (S.auxDef_7070 i) := rfl

theorem aux_lem_21719 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)] :
    IsClosed (S.iUnionDef_7 i) := by
  have hfin : (irreducibleComponents ↥(S.schemeDef_270 i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.auxDef_7070 i ⊆ irreducibleComponents ↥(S.schemeDef_270 i) := fun C hC =>
    ((S.aux_iff_lem_1941 i C).mp hC).1
  have h_step_30417 : (S.auxDef_7070 i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.auxDef_7070 i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion h_step_30417
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def auxDef_5344 (i : ℕ) : TopologicalSpace.Closeds ↥(S.schemeDef_270 i) :=
  ⟨closure (S.iUnionDef_7 i), isClosed_closure⟩

theorem aux_eq_lem_3259 (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i)] :
    (S.auxDef_5344 i : Set ↥(S.schemeDef_270 i)) = S.iUnionDef_7 i := by
  show closure (S.iUnionDef_7 i) = S.iUnionDef_7 i
  exact (S.aux_lem_21719 i).closure_eq

def schemeSheafDef_60 (i : ℕ) : (S.schemeDef_270 i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.auxDef_5344 i)

theorem scheme_sheaf_eq_lem_20 (i : ℕ) :
    S.schemeSheafDef_60 i = Scheme.IdealSheafData.vanishingIdeal (S.auxDef_5344 i) := rfl

abbrev schemeDef_137 (i : ℕ) : Scheme.{u} := (S.schemeSheafDef_60 i).subscheme

abbrev auxDef_10336 (i : ℕ) : S.schemeDef_137 i ⟶ S.schemeDef_270 i := (S.schemeSheafDef_60 i).subschemeι

def auxDef_12812 (i : ℕ) : (S.schemeDef_270 i).Opens := (S.auxDef_5344 i).compl

theorem aux_lem_20183 (i : ℕ) :
    ((S.auxDef_12812 i : (S.schemeDef_270 i).Opens) : Set ↥(S.schemeDef_270 i)) =
      (S.auxDef_5344 i : Set ↥(S.schemeDef_270 i))ᶜ := rfl

def sheafComapDef_4 (i : ℕ) : (S.schemeDef_270 i).IdealSheafData :=
  (S.sheafDef_18 i).comap (S.auxDef_6486 i)

theorem comap_eq_lem_53 (i : ℕ) :
    S.sheafComapDef_4 i = (S.sheafDef_18 i).comap (S.auxDef_6486 i) := rfl

def schemeSheafComapDef_16 (i : ℕ) : (S.schemeDef_270 i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫ (S.auxDef_12812 i).ι)

theorem scheme_comap_lem (i : ℕ) :
    S.schemeSheafComapDef_16 i =
      Scheme.Hom.ker
        (((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).subschemeι ≫
          (S.auxDef_12812 i).ι) := rfl

def schemeDef_44 (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.schemeDef_137 j) i

@[simp] theorem scheme_eq_lem_93 : S.schemeDef_44 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem aux_eq_lem_15760 (i : ℕ) :
    S.schemeDef_44 (i + 1) = (S.schemeDef_44 i ⨿ S.schemeDef_137 i) := rfl

abbrev schemeDef_216 (i : ℕ) : Scheme.{u} := S.schemeDef_270 i ⨿ S.schemeDef_44 i

def aux_sym_275 (i : ℕ) : S.schemeDef_216 (i + 1) ⟶ S.schemeDef_216 i :=
  coprod.desc (S.auxDef_9120 i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i)
        (S.auxDef_10336 i ≫ coprod.inl) :
      S.schemeDef_44 i ⨿ S.schemeDef_137 i ⟶ S.schemeDef_216 i)

theorem aux_lem_14829 (i : ℕ) :
    (coprod.inl : S.schemeDef_270 (i + 1) ⟶ S.schemeDef_216 (i + 1)) ≫ S.aux_sym_275 i =
      S.auxDef_9120 i ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) := by
  exact coprod.inl_desc _ _

def aux_sym_4984 (i : ℕ) : (S.schemeDef_216 i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.schemeSheafComapDef_16 i).subschemeι ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i))

theorem scheme_lem_67 (i : ℕ) :
    S.aux_sym_4984 i =
      Scheme.Hom.ker
        ((S.schemeSheafComapDef_16 i).subschemeι ≫
          (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) := rfl

private theorem scheme_exists_of_sheaf_lem_4 {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem scheme_eq_lem_22 {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have h_step_4420 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have aux_sym_3668 : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem aux_eq_lem_11914 :
    ∃ e : S.schemeDef_216 0 ≅ Y,
      (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ e.hom ≫
          (S.emb ≫ S.aux_sym_5623.isoZero.inv) = S.auxDef_6486 0 := by
  have := S.fld_1424
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.aux_sym_5623.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := scheme_eq_lem_22 (S.emb ≫ S.aux_sym_5623.isoZero.inv)
  exact scheme_exists_of_sheaf_lem_4 (Scheme.Hom.ker (S.emb ≫ S.aux_sym_5623.isoZero.inv))
    (S.emb ≫ S.aux_sym_5623.isoZero.inv) e0 he0

def auxDef_9786 : S.schemeDef_216 0 ≅ Y := S.aux_eq_lem_11914.choose

theorem aux_eq_lem_14300 :
    (coprod.inl : S.schemeDef_270 0 ⟶ S.schemeDef_216 0) ≫ S.auxDef_9786.hom ≫
        (S.emb ≫ S.aux_sym_5623.isoZero.inv) = S.auxDef_6486 0 :=
  S.aux_eq_lem_11914.choose_spec

def schemeDef_219 : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.aux_sym_275 i).op)).leftOp

theorem aux_eq_lem_13098 (i : ℕ) : S.schemeDef_219.obj (Opposite.op i) = S.schemeDef_216 i := rfl

theorem aux_eq_lem_7515 (i : ℕ) :
    S.schemeDef_219.map (homOfLE (Nat.le_succ i)).op = S.aux_sym_275 i := by
  show ((Functor.ofSequence fun j => (S.aux_sym_275 j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.aux_sym_275 i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def auxDef_5065 : Prop :=
  ∀ i, i < S.aux_sym_272 → AuxNs5124 (S.schemeDef_219.map (homOfLE (Nat.le_succ i)).op) (S.aux_sym_4984 i)

def auxDef_5174 (h : S.auxDef_5065) : AuxStruct71 Y where
  length := S.aux_sym_272
  aux_sym_8097 := S.schemeDef_219
  isoZero := S.auxDef_9786
  center := S.aux_sym_4984
  fld_1324 := h

@[simp] theorem aux_eq_lem_11673 (h : S.auxDef_5065) : (S.auxDef_5174 h).length = S.aux_sym_272 := rfl

@[simp] theorem aux_eq_lem_1798 (h : S.auxDef_5065) : (S.auxDef_5174 h).aux_sym_8097 = S.schemeDef_219 := rfl

theorem aux_eq_lem_6261 (h : S.auxDef_5065) : (S.auxDef_5174 h).isoZero = S.auxDef_9786 := rfl

@[simp] theorem aux_eq_lem_5236 (h : S.auxDef_5065) (i : ℕ) :
    (S.auxDef_5174 h).center i = S.aux_sym_4984 i := rfl

def auxDef_2053 (h : S.auxDef_5065) : AuxStruct71 Y := (S.auxDef_5174 h).aux_decl_619

end AuxNs2614

def AuxNs2614.schemeDef_193 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] :
    AuxNs2614 k Y aux_sym_9633 where
  aux_sym_5981 := A
  dim := (h_step_13798 k Y aux_sym_9633).choose
  emb := (h_step_13798 k Y aux_sym_9633).choose_spec.choose
  fld_1424 := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.1
  scheme_fld_14 := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.2.1
  fld_301 := (h_step_13798 k Y aux_sym_9633).choose_spec.choose_spec.2.2
  fld_165 := aux_sym_4595 k ((h_step_13798 k Y aux_sym_9633).choose)
  fld_1689 := h_step_52795 k ((h_step_13798 k Y aux_sym_9633).choose)

def schemeDef_191 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
    [AlgebraicGeometry.QuasiCompact aux_sym_9633] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_5065

def auxDef_1544 (A : schemeSheafListDef_50.{u}) (h_step_13798 : schemeDef_284.{u})
    (h_step_52795 : sheafListDef_8.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (h : schemeDef_191 A h_step_13798 h_step_52795 aux_sym_4595) : AuxNs2866.{u} := by
  intro k _ _ Y aux_sym_9633 _ _ _ _
  exact (AuxNs2614.schemeDef_193 A h_step_13798 h_step_52795 aux_sym_4595 k Y aux_sym_9633).auxDef_2053 (h k Y aux_sym_9633)

end AuxNs6572

end
