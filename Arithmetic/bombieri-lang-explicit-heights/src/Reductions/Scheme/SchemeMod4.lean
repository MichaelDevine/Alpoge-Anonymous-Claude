import Mathlib
import Reductions.Scheme.SchemeMod8
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeMod6
import Reductions.Scheme.SchemeSheafList16
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeDefs3
import Reductions.Scheme.SchemeRingHomCompact3
import Reductions.Scheme.SchemeSheafListDefs8
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComapIff
import Reductions.Scheme.SchemeSheafComapLe2
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_scheme_lem_172 (E : AuxNs6100.{u}) (C : SchemeStruct.{u})
    (hinv : E.schemeDef_288) (h_step_1119 : E.schemeDef_13)
    (h_step_1732 : E.schemeDef_70)
    (hS : schemeDef_139.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (h_step_52795 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → AuxNs918 q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)) (aux_sym_1632 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633] [AlgebraicGeometry.QuasiCompact aux_sym_9633]
    [AlgebraicGeometry.LocallyOfFiniteType aux_sym_1632] [AlgebraicGeometry.QuasiCompact aux_sym_1632]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ aux_sym_9633 = aux_sym_1632) :
    AuxNs3978 u (E k V aux_sym_1632 (C.aux_sym_10991 k V aux_sym_1632)) (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) := by
  obtain ⟨V'', h_step_19306, c, h_step_26767, h_step_16588, h_step_14312, h_step_51246, h_step_28304, h_step_26642, h_step_20521,
      ⟨G', f, h_step_22840, h_step_25212, hfcomp, h_step_52847⟩, ⟨H', g, h_step_6046, h_step_7896, h_step_23707, h_step_12825⟩⟩ :=
    scheme_eq_lem_43 hS aux_sym_4595 k (fun A q hq => h_step_52795 k A q hq)
      Y V aux_sym_9633 aux_sym_1632 (C.aux_sym_10991 k Y aux_sym_9633) (C.aux_sym_1070 k Y aux_sym_9633) (C.aux_sym_10991 k V aux_sym_1632) (C.aux_sym_1070 k V aux_sym_1632) u r hu
  have := h_step_26767
  have := h_step_16588
  have := h_step_14312
  have := h_step_51246
  have := h_step_28304
  have := h_step_26642
  have := h_step_25212
  have := h_step_7896
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : AuxNs3978 (c ≫ u) (E k V'' h_step_19306 G') (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) :=
    h_step_1119 k Y V'' aux_sym_9633 h_step_19306 (C.aux_sym_10991 k Y aux_sym_9633) G' f (c ≫ u) hfcomp h_step_52847
  have s2 : AuxNs3978 c (E k V'' h_step_19306 H') (E k V aux_sym_1632 (C.aux_sym_10991 k V aux_sym_1632)) :=
    h_step_1119 k V V'' aux_sym_1632 h_step_19306 (C.aux_sym_10991 k V aux_sym_1632) H' g c h_step_23707 h_step_12825
  have heq : (E k V'' h_step_19306 G').AuxNs202 (E k V'' h_step_19306 H') :=
    hinv k V'' h_step_19306 G' H' h_step_22840.some h_step_6046.some
  have s2' : AuxNs1146 c (E k V'' h_step_19306 H') (E k V aux_sym_1632 (C.aux_sym_10991 k V aux_sym_1632)) :=
    s2.of_scheme_lem_375
      (fun i hi => h_step_1732 k V aux_sym_1632 (C.aux_sym_10991 k V aux_sym_1632) i hi)
  have h_step_53770 : AuxNs1146 u ((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u)
      (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) :=
    of_scheme_lem_425 (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) u
  have hB' : AuxNs3978 u ((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619
      (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) := h_step_53770.of_scheme_lem_252
  have h_step_10688 : AuxNs1146 c
      ((((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619).schemeComapDef_4 c)
      (((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619) :=
    of_scheme_lem_425
      (((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619) c
  have hC : AuxNs3978 (c ≫ u)
      ((((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619).schemeComapDef_4 c)
      (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) := hB'.of_scheme_lem_183 h_step_10688
  have heq2 : (E k V'' h_step_19306 G').AuxNs202
      ((((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619).schemeComapDef_4 c) := s1.aux_decl_377 hC
  have hdesc : (E k V aux_sym_1632 (C.aux_sym_10991 k V aux_sym_1632)).AuxNs202
      (((E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)).schemeComapDef_4 u).aux_decl_619) :=
    AuxNs1146.aux_sym_188 s2' h_step_10688 (heq.symm.trans heq2)
  exact hB'.aux_lem_132 hdesc.symm

theorem of_scheme_lem_334 (E : AuxNs6100.{u})
    (C : SchemeStruct.{u})
    (hinv : E.schemeDef_288) (h_step_1119 : E.schemeDef_13)
    (h_step_1732 : E.schemeDef_70)
    (hS : schemeDef_139.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (h_step_52795 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → AuxNs918 q []) :
    schemeDef_291 (E.auxDef_6318 C.aux_sym_10991) := by
  intro k _ _ Y V aux_sym_9633 aux_sym_1632 _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact of_scheme_lem_172 E C hinv h_step_1119 h_step_1732 hS aux_sym_4595 h_step_52795 k Y V aux_sym_9633 aux_sym_1632
    φ 0 hφ

theorem of_scheme_lem_93 (E : AuxNs6100.{u})
    (C : SchemeStruct.{u})
    (hinv : E.schemeDef_288) (h_step_1119 : E.schemeDef_13)
    (h_step_1732 : E.schemeDef_70)
    (hS : schemeDef_139.{u}) (aux_sym_4595 : auxDef_9415.{u})
    (h_step_52795 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → AuxNs918 q []) :
    schemeDef_118 (E.auxDef_6318 C.aux_sym_10991) := by
  intro k _ _ Y W aux_sym_9633 aux_sym_5994 _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : AuxNs3978 φ (E k W aux_sym_5994 (C.aux_sym_10991 k W aux_sym_5994)) (E k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633)) :=
    of_scheme_lem_172 E C hinv h_step_1119 h_step_1732 hS aux_sym_4595 h_step_52795 k Y W aux_sym_9633 aux_sym_5994
      φ 0 hφ
  exact hpb.of_scheme_lem_375
    (fun i hi => h_step_1732 k Y aux_sym_9633 (C.aux_sym_10991 k Y aux_sym_9633) i hi)

end AuxNs6572

end
