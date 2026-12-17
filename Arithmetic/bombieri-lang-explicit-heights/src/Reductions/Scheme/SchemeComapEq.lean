import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafLinearMapMem
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace AuxNs6572

namespace AuxStruct71

variable {X : Scheme.{u}}

@[simp]
theorem aux_eq_lem_14093 (s : AuxStruct71 X) {i : ℕ} (h : i ≤ i) :
    s.aux_decl_44 h = 𝟙 (s.auxDef_136 i) := by
  rw [s.aux_eq_lem_11837, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.aux_sym_8097.map_id]

theorem aux_eq_lem_9102 (s : AuxStruct71 X) :
    s.isoZero.inv ≫ s.aux_sym_535 0 = 𝟙 X := by
  rw [s.aux_eq_lem_621, s.isoZero.inv_hom_id]

theorem aux_eq_lem_9426 (s : AuxStruct71 X) :
    s.aux_sym_535 0 ≫ s.isoZero.inv = 𝟙 (s.auxDef_136 0) := by
  rw [s.aux_eq_lem_621, s.isoZero.hom_inv_id]

instance h_step_10269 (s : AuxStruct71 X) : IsIso (s.aux_sym_535 0) := by
  rw [s.aux_eq_lem_621]
  infer_instance

@[reassoc, simp]
theorem eq_of_scheme_lem_138 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_5 φ h ≫ pullback.fst φ (s.aux_sym_535 i) = pullback.fst φ (s.aux_sym_535 i') :=
  s.eq_of_scheme_lem_6 φ h

@[reassoc, simp]
theorem of_scheme_lem_439 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_5 φ h ≫ pullback.snd φ (s.aux_sym_535 i) =
      pullback.snd φ (s.aux_sym_535 i') ≫ s.aux_decl_44 h :=
  s.eq_of_scheme_lem_5 φ h

private theorem eq_of_scheme_lem_448 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.schemeDef_5 φ h = 𝟙 (pullback φ (s.aux_sym_535 a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.eq_of_scheme_lem_6, Category.id_comp]
  · rw [s.eq_of_scheme_lem_5, s.aux_eq_lem_14093, Category.comp_id, Category.id_comp]

private theorem eq_of_scheme_lem_509 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.schemeDef_5 φ hca = s.schemeDef_5 φ hba ≫ s.schemeDef_5 φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.eq_of_scheme_lem_6, Category.assoc, s.eq_of_scheme_lem_6, s.eq_of_scheme_lem_6]
  · rw [s.eq_of_scheme_lem_5, Category.assoc, s.eq_of_scheme_lem_5, ← Category.assoc,
      s.eq_of_scheme_lem_5, Category.assoc, s.aux_eq_lem_9867]

def schemeDef_46 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.aux_sym_535 i.unop)
  map {_ _} f := s.schemeDef_5 φ (leOfHom f.unop)
  map_id i := eq_of_scheme_lem_448 s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    eq_of_scheme_lem_509 s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem eq_of_scheme_lem_398 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.schemeDef_46 φ).obj (op i) = pullback φ (s.aux_sym_535 i) := rfl

@[simp]
theorem eq_of_scheme_lem_183 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.schemeDef_46 φ).map (homOfLE h).op = s.schemeDef_5 φ h := rfl

theorem of_scheme_lem_56 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.aux_sym_535 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.aux_sym_535 0)) ≫ s.aux_sym_535 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.aux_sym_535 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance h_step_777 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.aux_sym_535 0)) :=
  s.of_scheme_lem_56 φ

def schemeDef_221 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.schemeDef_46 φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.aux_sym_535 0)) (s.of_scheme_lem_56 φ)

@[simp]
theorem eq_of_scheme_lem_74 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.schemeDef_221 φ).hom = pullback.fst φ (s.aux_sym_535 0) := rfl

theorem of_scheme_lem_299 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.aux_sym_535 (i + 1))) (s.schemeDef_5 φ (Nat.le_succ i))
      (s.aux_sym_1013 i) (pullback.snd φ (s.aux_sym_535 i)) := by
  have t : IsPullback (pullback.snd φ (s.aux_sym_535 i)) (pullback.fst φ (s.aux_sym_535 i))
      (s.aux_sym_535 i) φ := (IsPullback.of_hasPullback φ (s.aux_sym_535 i)).flip
  have hfst : s.schemeDef_5 φ (Nat.le_succ i) ≫ pullback.fst φ (s.aux_sym_535 i)
      = pullback.fst φ (s.aux_sym_535 (i + 1)) := s.eq_of_scheme_lem_6 φ (Nat.le_succ i)
  have h_step_9727 : s.aux_sym_1013 i ≫ s.aux_sym_535 i = s.aux_sym_535 (i + 1) := by
    rw [s.aux_eq_lem_9810, s.aux_eq_lem_4611]
  have hsnd : pullback.snd φ (s.aux_sym_535 (i + 1)) ≫ s.aux_sym_1013 i
      = s.schemeDef_5 φ (Nat.le_succ i) ≫ pullback.snd φ (s.aux_sym_535 i) := by
    rw [s.eq_of_scheme_lem_5, s.aux_eq_lem_9810]
  have sq : IsPullback (pullback.snd φ (s.aux_sym_535 (i + 1)))
      (s.schemeDef_5 φ (Nat.le_succ i) ≫ pullback.fst φ (s.aux_sym_535 i))
      (s.aux_sym_1013 i ≫ s.aux_sym_535 i) φ := by
    rw [hfst, h_step_9727]
    exact (IsPullback.of_hasPullback φ (s.aux_sym_535 (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem comap_of_scheme_lem_7 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    AuxNs5124 ((s.schemeDef_46 φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))) :=
  (s.aux_lem_28122 i hi).comap_of_scheme_sheaf_lem_36 (pullback.snd φ (s.aux_sym_535 i))
    (s.of_scheme_lem_299 φ i)

def schemeComapDef_4 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    AuxStruct71 X' where
  length := s.length
  aux_sym_8097 := s.schemeDef_46 φ
  isoZero := s.schemeDef_221 φ
  center i := (s.center i).comap (pullback.snd φ (s.aux_sym_535 i))
  fld_1324 i hi := comap_of_scheme_lem_7 s φ i hi

@[simp]
theorem eq_of_scheme_lem_229 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.schemeComapDef_4 φ).length = s.length := rfl

@[simp]
theorem eq_of_scheme_lem_426 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeComapDef_4 φ).auxDef_136 i = pullback φ (s.aux_sym_535 i) := rfl

@[simp]
theorem eq_of_scheme_lem_121 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeComapDef_4 φ).aux_sym_1013 i = s.schemeDef_5 φ (Nat.le_succ i) := rfl

@[simp]
theorem eq_of_scheme_lem_257 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.schemeComapDef_4 φ).isoZero.hom = pullback.fst φ (s.aux_sym_535 0) := rfl

@[simp]
theorem comap_eq_of_scheme_lem_23 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.schemeComapDef_4 φ).center i = (s.center i).comap (pullback.snd φ (s.aux_sym_535 i)) := rfl

end AuxStruct71

theorem of_scheme_lem_425 {X X' : Scheme.{u}} (s : AuxStruct71 X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : AuxNs1146 φ (s.schemeComapDef_4 φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.aux_sym_535 i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.aux_sym_535 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.aux_sym_535 0) ≫ φ
    rw [← s.aux_eq_lem_621, pullback.condition]
  · intro i _
    exact s.of_scheme_lem_299 φ i
  · intro i _
    rfl

end AuxNs6572
