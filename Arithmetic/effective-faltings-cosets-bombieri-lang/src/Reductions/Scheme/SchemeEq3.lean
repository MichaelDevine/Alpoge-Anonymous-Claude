import Mathlib
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace AuxNs6572.AuxStruct71

variable {X : Scheme.{u}}

theorem aux_eq_lem_11837 (s : AuxStruct71 X) {i i' : ℕ} (h : i ≤ i') :
    s.aux_decl_44 h = s.aux_sym_8097.map (homOfLE h).op := rfl

theorem aux_eq_lem_9867 (s : AuxStruct71 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    s.aux_decl_44 hjl ≫ s.aux_decl_44 hij = s.aux_decl_44 (hij.trans hjl) :=
  (s.aux_sym_8097.map_comp (homOfLE hjl).op (homOfLE hij).op).symm

theorem aux_eq_lem_12019 (s : AuxStruct71 X) {i : ℕ} (h : i ≤ i) : s.aux_decl_44 h = 𝟙 (s.auxDef_136 i) := by
  rw [aux_eq_lem_11837, show (homOfLE h).op = 𝟙 (op i) from rfl, s.aux_sym_8097.map_id]

theorem aux_eq_lem_9810 (s : AuxStruct71 X) (i : ℕ) :
    s.aux_sym_1013 i = s.aux_decl_44 (Nat.le_succ i) := rfl

theorem aux_lem_28122 (s : AuxStruct71 X) (i : ℕ) (h : i < s.length) :
    AuxNs5124 (s.aux_sym_1013 i) (s.center i) := s.fld_1324 i h

theorem aux_eq_lem_8889 (s : AuxStruct71 X) (i : ℕ) :
    s.aux_sym_535 i = s.aux_decl_44 (Nat.zero_le i) ≫ s.isoZero.hom := rfl

theorem aux_eq_lem_621 (s : AuxStruct71 X) : s.aux_sym_535 0 = s.isoZero.hom := by
  rw [aux_eq_lem_8889, s.aux_eq_lem_12019, Category.id_comp]

theorem aux_eq_lem_14680 (s : AuxStruct71 X) (i : ℕ) :
    s.aux_sym_535 (i + 1) = s.aux_sym_1013 i ≫ s.aux_sym_535 i := by
  rw [aux_eq_lem_9810]
  exact (s.aux_eq_lem_4611 (Nat.le_succ i)).symm

theorem aux_eq_lem_7528 (s : AuxStruct71 X) : s.auxDef_109 = s.aux_sym_535 s.length := rfl

theorem eq_of_scheme_lem_6 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_5 φ h ≫ pullback.fst φ (s.aux_sym_535 i) = pullback.fst φ (s.aux_sym_535 i') :=
  Eq.trans (pullback.lift_fst _ _ _) (Category.comp_id _)

theorem eq_of_scheme_lem_5 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.schemeDef_5 φ h ≫ pullback.snd φ (s.aux_sym_535 i)
      = pullback.snd φ (s.aux_sym_535 i') ≫ s.aux_decl_44 h :=
  pullback.lift_snd _ _ _

end AuxNs6572.AuxStruct71
