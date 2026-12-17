import Mathlib
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafComapEq21
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeCompactEq
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_32 (A : schemeSheafListDef_50.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : AuxNs2963 I) (aux_sym_5952 : AuxNs2963 J)
    (E : List X.IdealSheafData) (hE h_step_42058 : AuxNs918 p E) :
    (A k X p I hI E hE).toAuxStruct71 = (A k X p J aux_sym_5952 E h_step_42058).toAuxStruct71 := by
  subst hIJ
  rfl

private theorem of_scheme_lem_297 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : AuxStruct71 X'} {t : AuxStruct71 X} (h : s1 = s2) (H : AuxNs3978 φ s1 t) :
    AuxNs3978 φ s2 t := by
  subst h
  exact H

theorem of_scheme_lem_477
    (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A) (hw : schemeDef_197 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : AuxNs5119 k Y p) (D' : AuxNs5119 k Y' p')
    (φ : D'.aux_sym_2645 ⟶ D.aux_sym_2645) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.aux_sym_4708 = D'.aux_sym_4708)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    AuxNs3978 ψ (auxDef_4747 A hw k Y' p' D')
      (auxDef_4747 A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have aux_sym_5181 : D'.emb.ker = D.emb.ker.comap φ :=
    comap_eq_of_scheme_lem_39 hsq.flip
  have hI' : AuxNs2963 (D.emb.ker.comap φ) := aux_sym_5181 ▸ D'.fld_1829
  have h_step_42058 : AuxNs918 D'.aux_sym_4708
      (List.map (fun Z => Z.comap φ) ([] : List D.aux_sym_2645.IdealSheafData)) := D'.sheaf_list_fld
  have h0 := hA.fld_2714 k D.aux_sym_2645 D.aux_sym_4708 D.emb.ker
      D.fld_1829 [] D.sheaf_list_fld D'.aux_sym_2645 D'.aux_sym_4708 φ hφ hI' h_step_42058
  have hpb : AuxNs3978 φ (D'.auxDef_5775 A).aux_sym_5623 (D.auxDef_5775 A).aux_sym_5623 := by
    rw [AuxNs5119.aux_lem_33061, AuxNs5119.aux_lem_33061]
    exact of_scheme_lem_297
      (eq_of_scheme_sheaf_lem_32 A k D'.aux_sym_2645 D'.aux_sym_4708
        (D.emb.ker.comap φ) D'.emb.ker aux_sym_5181.symm hI' _ [] h_step_42058 _) h0
  have h_step_2742 : AlgebraicGeometry.Flat
      (show (D'.auxDef_5775 A).aux_sym_2645 ⟶ (D.auxDef_5775 A).aux_sym_2645 from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [eq_of_scheme_lem_419, eq_of_scheme_lem_419]
  exact (auxDef_2460 (D.auxDef_5775 A) (D'.auxDef_5775 A) φ ψ
    hsq.flip hpb).aux_lem_6122 _ _

theorem aux_lem_9599
    (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A) (hw : schemeDef_197 A) :
    AuxNs6100.schemeDef_13 (auxDef_4747 A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact of_scheme_lem_477 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem of_scheme_sheaf_lem_33
    (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A) (hw : schemeDef_197 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : AuxNs5119 k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (aux_sym_125 p K)]
    (aux_sym_5181 : AuxNs2963 (D.auxDef_6768 K).ker)
    (h_step_52795 : AuxNs918 (schemeDef_229 D.aux_sym_4708 K)
      ([] : List (aux_sym_125 D.aux_sym_4708 K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (aux_sym_125 p K) := of_scheme_lem_26 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 p K) :=
      of_scheme_lem_296 p K
    haveI : AlgebraicGeometry.QuasiCompact (schemeDef_229 p K) :=
      of_scheme_lem_413 p K
    AuxNs1146 (schemeDef_148 p K)
      (auxDef_4747 A hw K (aux_sym_125 p K) (schemeDef_229 p K)
        (D.sheafListDef_12 K aux_sym_5181 h_step_52795))
      (auxDef_4747 A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (aux_sym_125 p K) := of_scheme_lem_26 p K
  have : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 p K) :=
    of_scheme_lem_296 p K
  have : AlgebraicGeometry.QuasiCompact (schemeDef_229 p K) :=
    of_scheme_lem_413 p K
  have : AlgebraicGeometry.IsAffine (aux_sym_125 D.aux_sym_4708 K) :=
    AuxNs5119.aux_lem_15278 D K
  have : AlgebraicGeometry.Smooth (schemeDef_229 D.aux_sym_4708 K) :=
    AuxNs5119.aux_lem_16871 D K
  have : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_229 D.aux_sym_4708 K) :=
    AuxNs5119.aux_lem_16355 D K
  have : AlgebraicGeometry.QuasiCompact (schemeDef_229 D.aux_sym_4708 K) :=
    AuxNs5119.aux_lem_1138 D K
  have : AlgebraicGeometry.Flat (schemeDef_148 D.aux_sym_4708 K) := inferInstance
  have : AlgebraicGeometry.Surjective (schemeDef_148 p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.auxDef_6768 K) := inferInstance
  show AuxNs1146 (schemeDef_148 p K)
      (auxDef_4747 A hw K (aux_sym_125 p K) (schemeDef_229 p K)
        (D.sheafListDef_12 K aux_sym_5181 h_step_52795))
      (auxDef_4747 A hw k Y p D)
  have h_step_45614 : (D.auxDef_6768 K).ker
      = D.emb.ker.comap (schemeDef_148 D.aux_sym_4708 K) :=
    comap_eq_of_scheme_lem_39 (D.aux_lem_17690 K).flip
  have hI' : AuxNs2963 (D.emb.ker.comap (schemeDef_148 D.aux_sym_4708 K)) :=
    h_step_45614 ▸ aux_sym_5181
  have h_step_42058 : AuxNs918 (schemeDef_229 D.aux_sym_4708 K)
      (List.map (fun Z => Z.comap (schemeDef_148 D.aux_sym_4708 K))
        ([] : List D.aux_sym_2645.IdealSheafData)) := h_step_52795
  have h0 := hA.base_change k D.aux_sym_2645 D.aux_sym_4708 D.emb.ker D.fld_1829
      [] D.sheaf_list_fld K (algebraMap k K) hI' h_step_42058
  have hpb : AuxNs3978 (schemeDef_148 D.aux_sym_4708 K)
      ((D.sheafListDef_12 K aux_sym_5181 h_step_52795).auxDef_5775 A).aux_sym_5623
      (D.auxDef_5775 A).aux_sym_5623 := by
    rw [AuxNs5119.aux_lem_33061, AuxNs5119.aux_lem_33061]
    exact of_scheme_lem_297
      (eq_of_scheme_sheaf_lem_32 A K (aux_sym_125 D.aux_sym_4708 K)
        (schemeDef_229 D.aux_sym_4708 K)
        (D.emb.ker.comap (schemeDef_148 D.aux_sym_4708 K)) (D.auxDef_6768 K).ker
        h_step_45614.symm hI' _ [] h_step_42058 _) h0
  have h_step_2742 : AlgebraicGeometry.Flat
      (show ((D.sheafListDef_12 K aux_sym_5181 h_step_52795).auxDef_5775 A).aux_sym_2645 ⟶
          (D.auxDef_5775 A).aux_sym_2645 from schemeDef_148 D.aux_sym_4708 K) :=
    (inferInstance : AlgebraicGeometry.Flat (schemeDef_148 D.aux_sym_4708 K))
  rw [eq_of_scheme_lem_419, eq_of_scheme_lem_419]
  refine AuxNs3978.of_scheme_lem_375 ?_ ?_
  · exact (auxDef_2460 (D.auxDef_5775 A)
      ((D.sheafListDef_12 K aux_sym_5181 h_step_52795).auxDef_5775 A) (schemeDef_148 D.aux_sym_4708 K)
      (schemeDef_148 p K) (D.aux_lem_17690 K).flip hpb).aux_lem_6122 _ _
  · intro i hi
    exact AuxStruct71.aux_ne_lem_157 ((D.auxDef_5775 A).auxDef_5174 _) hi

theorem aux_lem_28433
    (A : schemeSheafListDef_50.{u}) (hA : AuxNs6718 A) (hw : schemeDef_197 A) :
    AuxNs6100.schemeDef_259 (auxDef_4747 A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ aux_sym_5181 h_step_52795
  exact of_scheme_sheaf_lem_33 A hA hw k Y p D K aux_sym_5181 h_step_52795

end AuxNs6572
