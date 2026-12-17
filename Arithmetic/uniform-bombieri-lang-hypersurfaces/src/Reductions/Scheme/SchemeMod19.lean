import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq10
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafComapEq18
import Reductions.Scheme.SchemeComapEq2
import Reductions.Scheme.SchemeMod18
import Reductions.Scheme.SchemeSheafComapDefs2
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

theorem of_scheme_lem_408
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : AuxStruct155 S) (s' : AuxStruct155 S')
    (hs : s.schemeDef_140) (hs' : s'.schemeDef_140)
    (hpb : AuxNs1146 h' s'.auxDef_203 s.auxDef_203) :
    AuxNs1146 h (schemeDef_43 ι' s' hres hno hs').auxDef_203
      (schemeDef_43 ι s hres hno hs).auxDef_203 := by
  have hstrict : AuxNs1146 h
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)
      ((schemeDef_43 ι s hres hno hs).auxDef_203) :=
    of_scheme_lem_425 ((schemeDef_43 ι s hres hno hs).auxDef_203) h
  have hN : ∀ i : ℕ, i ≤ ((schemeDef_43 ι s hres hno hs).auxDef_203).length →
      AlgebraicGeometry.IsLocallyNoetherian (((schemeDef_43 ι s hres hno hs).auxDef_203).auxDef_136 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((schemeDef_43 ι s hres hno hs).auxDef_203).auxDef_136 i) :=
      of_scheme_lem_423 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).auxDef_136 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).auxDef_136 i) :=
      of_scheme_lem_512
        (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) i hi
    infer_instance
  have h_step_7236 : AuxNs6746 ι' s'.auxDef_203
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) :=
    AuxNs6746.of_scheme_lem_434 ι ι' h h' hsq s.auxDef_203
      ((schemeDef_43 ι s hres hno hs).auxDef_203) s'.auxDef_203
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) hN hN'
      (of_scheme_lem_489 ι s hres hno hs) hpb hstrict
  have hequiv : ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)).AuxNs202
      ((schemeDef_43 ι' s' hres hno hs').auxDef_203) :=
    AuxNs6746.of_scheme_lem_167 ι' h_step_7236
      (of_scheme_lem_489 ι' s' hres hno hs')
  exact AuxNs1146.of_scheme_lem_298 hstrict hequiv

theorem of_scheme_lem_147
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : AuxStruct155 S) (s' : AuxStruct155 S')
    (hs : s.schemeDef_140) (hs' : s'.schemeDef_140)
    (hpb : AuxNs3978 h' s'.auxDef_203 s.auxDef_203) :
    AuxNs3978 h (schemeDef_43 ι' s' hres hno hs').auxDef_203
      (schemeDef_43 ι s hres hno hs).auxDef_203 := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have h_step_51249 : AuxNs1146 h' (s.auxDef_203.schemeComapDef_4 h') s.auxDef_203 :=
    of_scheme_lem_425 s.auxDef_203 h'
  have hstrict : AuxNs1146 h
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)
      ((schemeDef_43 ι s hres hno hs).auxDef_203) :=
    of_scheme_lem_425 ((schemeDef_43 ι s hres hno hs).auxDef_203) h
  have hN : ∀ i : ℕ, i ≤ ((schemeDef_43 ι s hres hno hs).auxDef_203).length →
      AlgebraicGeometry.IsLocallyNoetherian (((schemeDef_43 ι s hres hno hs).auxDef_203).auxDef_136 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((schemeDef_43 ι s hres hno hs).auxDef_203).auxDef_136 i) :=
      of_scheme_lem_423 ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).auxDef_136 i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h).auxDef_136 i) :=
      of_scheme_lem_512
        (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) i hi
    infer_instance
  have h_step_7236 : AuxNs6746 ι' (s.auxDef_203.schemeComapDef_4 h')
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) :=
    AuxNs6746.of_scheme_lem_434 ι ι' h h' hsq s.auxDef_203
      ((schemeDef_43 ι s hres hno hs).auxDef_203) (s.auxDef_203.schemeComapDef_4 h')
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) hN hN'
      (of_scheme_lem_489 ι s hres hno hs) h_step_51249 hstrict
  have h_step_36022 : AuxNs6746 ι' (s.auxDef_203.schemeComapDef_4 h').aux_decl_619
      ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)).aux_decl_619 :=
    of_scheme_lem_339 ι' (s.auxDef_203.schemeComapDef_4 h')
      (((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h) hN' h_step_7236
  have heq : ((s.auxDef_203.schemeComapDef_4 h').aux_decl_619).AuxNs202 s'.auxDef_203 :=
    AuxNs3978.aux_decl_377 h_step_51249.of_scheme_lem_252 hpb
  have h_step_4396 : AuxNs6746 ι' s'.auxDef_203
      ((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)).aux_decl_619 :=
    AuxNs6746.of_scheme_lem_103 ι' heq h_step_36022
  have h_step_55023 : (((((schemeDef_43 ι s hres hno hs).auxDef_203).schemeComapDef_4 h)).aux_decl_619).AuxNs202
      ((schemeDef_43 ι' s' hres hno hs').auxDef_203) :=
    AuxNs6746.of_scheme_lem_167 ι' h_step_4396
      (of_scheme_lem_489 ι' s' hres hno hs')
  exact AuxNs3978.aux_lem_132 hstrict.of_scheme_lem_252 h_step_55023

end AuxNs6572
