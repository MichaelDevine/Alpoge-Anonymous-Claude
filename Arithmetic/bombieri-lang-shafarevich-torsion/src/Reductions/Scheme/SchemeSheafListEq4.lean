import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafListEq8
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList42
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeISup2
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_269 {X Y : Scheme.{u}} (e : X ≅ Y) :
    schemeDef_59 X = schemeDef_59 Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [eq_of_scheme_lem_418, eq_of_scheme_lem_418, aux_eq_lem_15281 f]

theorem aux_lem_19825 : auxDef_12866.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (eq_of_scheme_lem_269 s.toAuxStruct71.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toAuxStruct71.length := hi
      have hn : n ≤ s.toAuxStruct71.length := Nat.le_of_lt hlt
      have hvalid := AuxNs6492.AuxNs91.aux_sym_217 aux_lem_22218 hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.schemeDef_142 n) :=
        hvalid.fld_2769
      have hqc : AlgebraicGeometry.QuasiCompact (s.schemeDef_142 n) :=
        hvalid.fld_16
      have h_step_52795 : AuxNs3933 (s.schemeDef_142 n) (s.toAuxStruct71.center n) (s.boundary n) := by
        rw [AuxNs4161.aux_eq_lem_10800]
        exact s.aux_sym_2162 n hlt
      have hb : schemeDef_59 (s.toAuxStruct71.auxDef_136 (n + 1)) ≤ schemeDef_59 (s.toAuxStruct71.auxDef_136 n) :=
        le_of_scheme_sheaf_lem_43 (s.schemeDef_142 n) (s.toAuxStruct71.aux_sym_1013 n)
          (s.toAuxStruct71.center n) (s.boundary n) h_step_52795
          (s.toAuxStruct71.aux_lem_28122 n hlt)
      exact le_trans hb (ih hn)

private theorem eq_of_scheme_sheaf_lem_387 {X : Scheme.{u}} (E : List X.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 E = sheafListDef_4 E := by
  unfold AuxNs6492.schemeSheafListDef_7 sheafListDef_4
  apply List.filter_congr
  intro D _
  simp

namespace AuxNs6492

theorem aux_lem_28706 : AuxNs6492.sheafListDef_7.{u} := by
  intro T E hV h_step_12015
  have aux_sym_4595 : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have h : sheafListDef_4 T.boundary = sheafListDef_4 E := by
    rw [← eq_of_scheme_sheaf_lem_387, ← eq_of_scheme_sheaf_lem_387]
    exact (AuxNs6492.iff_of_scheme_sheaf_lem_17 T.boundary E).mp h_step_12015
  exact ⟨hV.charZero, hV.fld_2769, hV.fld_1223, hV.one_le_mult,
    hV.fld_16, hV.smooth,
    of_scheme_sheaf_lem_297 T.aux_sym_535 T.boundary E h hV.aux_sym_2968⟩

end AuxNs6492

end AuxNs6572

end
