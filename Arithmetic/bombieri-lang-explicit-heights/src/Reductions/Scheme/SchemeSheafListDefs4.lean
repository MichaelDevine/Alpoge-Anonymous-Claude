import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

structure AuxNs4874 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  aux_sym_4760 : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  aux_sym_2162 : AuxNs3933 p center E
  fld_1781 : schemeSheafDef_19 I center
  obj : Scheme.{u}
  map : obj ⟶ X
  fld_1324 : AuxNs5124 map center
  sheaf_fld : obj.IdealSheafData
  comap_fld_5 : schemeSheafComapDef_21 map center * sheaf_fld = I.comap map

namespace AuxNs4874

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def aux_sym_535 (s : AuxNs4874 p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem aux_eq_lem_8329 (s : AuxNs4874 p I E) : s.aux_sym_535 = s.map ≫ p := rfl

def aux_decl_737 (s : AuxNs4874 p I E) : s.obj.IdealSheafData :=
  schemeSheafComapDef_21 s.map s.center

theorem comap_eq_lem_22 (s : AuxNs4874 p I E) : s.aux_decl_737 = s.center.comap s.map := rfl

def auxDef_20 (s : AuxNs4874 p I E) : List s.obj.IdealSheafData :=
  E.map (schemeSheafDef_9 s.map s.center) ++ [s.aux_decl_737]

theorem aux_sym_1556 (s : AuxNs4874 p I E) :
    s.auxDef_20 = E.map (schemeSheafDef_9 s.map s.center) ++ [s.aux_decl_737] := rfl

theorem aux_lem_27295 (s : AuxNs4874 p I E) :
    schemeSheafComapDef_23 s.map s.center I s.sheaf_fld := s.comap_fld_5

end AuxNs4874

structure AuxNs1599 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends AuxStruct71 X where
  ideal : ∀ i : ℕ, (toAuxStruct71.auxDef_136 i).IdealSheafData
  boundary : ∀ i : ℕ, List (toAuxStruct71.auxDef_136 i).IdealSheafData
  aux_sym_3230 : ideal 0 = I.comap (toAuxStruct71.aux_sym_535 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toAuxStruct71.aux_sym_535 0))
  aux_sym_4760 : ∀ i, i < toAuxStruct71.length →
    AlgebraicGeometry.Smooth
      ((toAuxStruct71.center i).subschemeι ≫ toAuxStruct71.aux_sym_535 i ≫ p)
  aux_sym_2162 : ∀ i, i < toAuxStruct71.length →
    AuxNs3933 (toAuxStruct71.aux_sym_535 i ≫ p) (toAuxStruct71.center i) (boundary i)
  fld_1781 : ∀ i, i < toAuxStruct71.length →
    schemeSheafDef_19 (ideal i) (toAuxStruct71.center i)
  fld_2193 : ∀ i, i < toAuxStruct71.length →
    schemeSheafComapDef_21 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i) * ideal (i + 1) =
      (ideal i).comap (toAuxStruct71.aux_sym_1013 i)
  fld_44 : ∀ i, i < toAuxStruct71.length →
    boundary (i + 1) =
      (boundary i).map (schemeSheafDef_9 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i)) ++
        [schemeSheafComapDef_21 (toAuxStruct71.aux_sym_1013 i) (toAuxStruct71.center i)]

namespace AuxNs1599

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def schemeDef_134 (s : AuxNs1599 p I E) (i : ℕ) :
    s.toAuxStruct71.auxDef_136 i ⟶ Spec (CommRingCat.of k) :=
  s.toAuxStruct71.aux_sym_535 i ≫ p

theorem aux_eq_lem_14771 (s : AuxNs1599 p I E) (i : ℕ) :
    s.schemeDef_134 i = s.toAuxStruct71.aux_sym_535 i ≫ p := rfl

theorem aux_lem_5117 (s : AuxNs1599 p I E) (i : ℕ) (h : i < s.toAuxStruct71.length) :
    AlgebraicGeometry.Smooth ((s.toAuxStruct71.center i).subschemeι ≫ s.schemeDef_134 i) :=
  s.aux_sym_4760 i h

theorem aux_lem_28950 (s : AuxNs1599 p I E) (i : ℕ) (h : i < s.toAuxStruct71.length) :
    AuxNs3933 (s.schemeDef_134 i) (s.toAuxStruct71.center i) (s.boundary i) :=
  s.aux_sym_2162 i h

def aux_decl_737 (s : AuxNs1599 p I E) (i : ℕ) : (s.toAuxStruct71.auxDef_136 (i + 1)).IdealSheafData :=
  schemeSheafComapDef_21 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i)

theorem comap_eq_lem_22 (s : AuxNs1599 p I E) (i : ℕ) :
    s.aux_decl_737 i = (s.toAuxStruct71.center i).comap (s.toAuxStruct71.aux_sym_1013 i) := rfl

theorem aux_lem_18203 (s : AuxNs1599 p I E) (i : ℕ)
    (h : i < s.toAuxStruct71.length) :
    schemeSheafComapDef_23 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.fld_2193 i h

theorem aux_lem_24678 (s : AuxNs1599 p I E) (i : ℕ) (h : i < s.toAuxStruct71.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (schemeSheafDef_9 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i)) ++
        [s.aux_decl_737 i] :=
  s.fld_44 i h

def sheafDef_6 (s : AuxNs1599 p I E) :
    (s.toAuxStruct71.auxDef_136 s.toAuxStruct71.length).IdealSheafData :=
  s.ideal s.toAuxStruct71.length

theorem aux_eq_lem_7390 (s : AuxNs1599 p I E) :
    s.sheafDef_6 = s.ideal s.toAuxStruct71.length := rfl

def sheafListDef_15 (s : AuxNs1599 p I E) :
    List (s.toAuxStruct71.auxDef_136 s.toAuxStruct71.length).IdealSheafData :=
  s.boundary s.toAuxStruct71.length

theorem aux_eq_lem_12652 (s : AuxNs1599 p I E) :
    s.sheafListDef_15 = s.boundary s.toAuxStruct71.length := rfl

def auxDef_11702 (s : AuxNs1599 p I E) : Prop := s.sheafDef_6 = ⊤

theorem aux_iff_lem_1403 (s : AuxNs1599 p I E) : s.auxDef_11702 ↔ s.sheafDef_6 = ⊤ := Iff.rfl

end AuxNs1599

end AuxNs6572
