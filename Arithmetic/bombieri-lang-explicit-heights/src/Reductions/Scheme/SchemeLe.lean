import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafIdealIff3
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem aux_le_lem_2157 (T : AuxNs6492.{u}) (hT : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) (s : T.AuxNs274) :
    ∀ (i : ℕ), i ≤ s.toAuxStruct71.length →
      ∀ x : ↥(s.toAuxStruct71.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toAuxStruct71.isoZero.hom := inferInstance
      rw [s.aux_sym_3230, comap_eq_of_scheme_sheaf_lem_133]
      exact h_step_26621 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toAuxStruct71.length := hn
      have h_step_38333 := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 (n + 1)) :=
        AuxNs4161.aux_lem_2317 aux_lem_22218 hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toAuxStruct71.auxDef_136 (n + 1)) := inferInstance
      have aux_sym_4595 : AlgebraicGeometry.Smooth (s.schemeDef_142 n) :=
        AuxNs4161.aux_lem_15163 aux_lem_22218 hT s n (le_of_lt hn')
      have h_step_52795 : AuxNs3933 (s.schemeDef_142 n) (s.toAuxStruct71.center n) (s.boundary n) := by
        rw [AuxNs4161.aux_eq_lem_10800]
        exact s.aux_sym_2162 n hn'
      have hle : s.ideal n ≤ s.toAuxStruct71.center n ^ T.mult :=
        le_of_scheme_sheaf_lem_56 (s.schemeDef_142 n) (s.toAuxStruct71.center n) (s.ideal n)
          (s.boundary n) h_step_52795 T.mult (s.fld_1330 n hn')
      have heq : s.ideal (n + 1) =
          sheafComapDef_6 (s.toAuxStruct71.aux_sym_1013 n) (s.toAuxStruct71.center n)
            (s.ideal n) T.mult (s.toAuxStruct71.aux_lem_28122 n hn') hle :=
        eq_of_sheaf_comap_lem (s.toAuxStruct71.aux_sym_1013 n) (s.toAuxStruct71.center n)
          (s.ideal n) T.mult (s.toAuxStruct71.aux_lem_28122 n hn') hle
          (s.ideal (n + 1)) (s.fld_2193 n hn')
      rw [heq]
      exact le_of_scheme_sheaf_lem_48 T.base (s.schemeDef_142 n)
        (s.toAuxStruct71.aux_sym_1013 n) (s.toAuxStruct71.center n) (s.boundary n) h_step_52795
        (s.toAuxStruct71.aux_lem_28122 n hn') (s.ideal n) T.mult hle h_step_38333 x

end AuxNs6572
