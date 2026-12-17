import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComapEq6
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeRingHomContinuous
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

private theorem aux_lem_6980 {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : AuxStruct71 W) (u : AuxStruct71 V)
    (h1 : AuxNs1146 (r ≫ pullback.fst g g) u t)
    (h2 : AuxNs1146 (r ≫ pullback.snd g g) u t) :
    ∃ B : AuxStruct71 Y, AuxNs1146 g t B := by
  have hA : AuxNs1146 (pullback.fst g g) (t.schemeComapDef_4 (pullback.fst g g)) t :=
    of_scheme_lem_425 t (pullback.fst g g)
  have hC : AuxNs1146 (pullback.snd g g) (t.schemeComapDef_4 (pullback.snd g g)) t :=
    of_scheme_lem_425 t (pullback.snd g g)
  have h_step_25218 : AuxNs1146 r ((t.schemeComapDef_4 (pullback.fst g g)).schemeComapDef_4 r)
      (t.schemeComapDef_4 (pullback.fst g g)) :=
    of_scheme_lem_425 (t.schemeComapDef_4 (pullback.fst g g)) r
  have h_step_2826 : AuxNs1146 r ((t.schemeComapDef_4 (pullback.snd g g)).schemeComapDef_4 r)
      (t.schemeComapDef_4 (pullback.snd g g)) :=
    of_scheme_lem_425 (t.schemeComapDef_4 (pullback.snd g g)) r
  have e1 : u.AuxNs202 ((t.schemeComapDef_4 (pullback.fst g g)).schemeComapDef_4 r) :=
    h1.aux_lem_392 (h_step_25218.comp hA)
  have e2 : u.AuxNs202 ((t.schemeComapDef_4 (pullback.snd g g)).schemeComapDef_4 r) :=
    h2.aux_lem_392 (h_step_2826.comp hC)
  exact exists_of_scheme_lem_4 g t
    (AuxNs1146.aux_sym_188 h_step_25218 h_step_2826 (e1.symm.trans e2))

private theorem of_scheme_lem_74 {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : AuxStruct71 X') (B : AuxStruct71 X) (u : AuxStruct71 V)
    (h1 : AuxNs1146 α u s) (h2 : AuxNs1146 (α ≫ φ) u B) :
    AuxNs1146 φ s B := by
  have hbc : AuxNs1146 φ (B.schemeComapDef_4 φ) B := of_scheme_lem_425 B φ
  have h_step_13472 : AuxNs1146 α ((B.schemeComapDef_4 φ).schemeComapDef_4 α) (B.schemeComapDef_4 φ) :=
    of_scheme_lem_425 (B.schemeComapDef_4 φ) α
  have e : u.AuxNs202 ((B.schemeComapDef_4 φ).schemeComapDef_4 α) := h2.aux_lem_392 (h_step_13472.comp hbc)
  exact hbc.of_scheme_lem_298 (AuxNs1146.aux_sym_188 h1 h_step_13472 e).symm

theorem of_scheme_lem_407 (R : AuxNs2866.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    schemeDef_220 R := by
  intro hcover k hk aux_sym_6142 Y p h_step_9222 h_step_9184 hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, h_step_32797, h_step_16406⟩ := i_sup_eq_of_scheme_compact_lem Y
  have : AlgebraicGeometry.IsAffine (schemeDef_241 Y U) := of_scheme_lem_150 Y U h_step_32797
  have : CompactSpace ↥(schemeDef_241 Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (schemeDef_161 Y U) :=
    surjective_of_scheme_i_sup_lem_2 Y U h_step_16406
  obtain ⟨V, sV, r, h_step_24819, h_step_34001, h_step_30918, h_step_34354, h_step_33586, h_step_43211, hrq⟩ :=
    scheme_eq_lem_56 Y p U h_step_32797 (schemeDef_241 Y U)
      (schemeDef_161 Y U ≫ p) (schemeDef_161 Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (schemeDef_161 Y U) (schemeDef_161 Y U)) :=
    of_scheme_lem_25 Y U (schemeDef_241 Y U) (schemeDef_161 Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (schemeDef_161 Y U) (schemeDef_161 Y U)) :=
    of_scheme_lem_397 Y U (schemeDef_241 Y U) (schemeDef_161 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (schemeDef_161 Y U) (schemeDef_161 Y U)) :=
    surjective_of_scheme_i_sup_lem Y U h_step_16406 (schemeDef_241 Y U)
      (schemeDef_161 Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (schemeDef_161 Y U) (schemeDef_161 Y U)) :=
    surjective_of_scheme_lem_6 Y U (schemeDef_241 Y U)
      (schemeDef_161 Y U) V r
  have aux_sym_1386 : (r ≫ pullback.fst (schemeDef_161 Y U) (schemeDef_161 Y U)) ≫
      (schemeDef_161 Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have aux_sym_5010 : (r ≫ pullback.snd (schemeDef_161 Y U) (schemeDef_161 Y U)) ≫
      (schemeDef_161 Y U ≫ p) = sV := by
    have h := of_scheme_lem_92 Y U (schemeDef_241 Y U)
      (schemeDef_161 Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have aux_sym_799 := hcover k (schemeDef_241 Y U) V (schemeDef_161 Y U ≫ p) sV
    (r ≫ pullback.fst (schemeDef_161 Y U) (schemeDef_161 Y U)) aux_sym_1386
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have aux_sym_4050 := hcover k (schemeDef_241 Y U) V (schemeDef_161 Y U ≫ p) sV
    (r ≫ pullback.snd (schemeDef_161 Y U) (schemeDef_161 Y U)) aux_sym_5010
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := aux_lem_6980 (schemeDef_161 Y U) r
    (R k (schemeDef_241 Y U) (schemeDef_161 Y U ≫ p)) (R k V sV) aux_sym_799 aux_sym_4050
  refine ⟨B, hB.lt_of_scheme_lem_9
    (fun i hi => hR k (schemeDef_241 Y U) (schemeDef_161 Y U ≫ p) i hi), ?_⟩
  intro W' q' h_step_43103 h_step_31731 h_step_2356 h_step_36484 φ h_step_52981 h_step_7002 h_step_55466
  have : AlgebraicGeometry.Surjective φ := ⟨h_step_55466⟩
  obtain ⟨V', h_step_32614, r', h_step_19233, h_step_2548, h_step_44376, h_step_51453, h_step_7028, h_step_31471, h_step_8592⟩ :=
    scheme_eq_lem_56 Y p U h_step_32797 W' q' φ h_step_7002
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (schemeDef_161 Y U)) :=
    of_scheme_lem_25 Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (schemeDef_161 Y U)) :=
    of_scheme_lem_397 Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (schemeDef_161 Y U)) :=
    surjective_of_scheme_i_sup_lem Y U h_step_16406 W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (schemeDef_161 Y U)) :=
    surjective_of_scheme_lem_6 Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (schemeDef_161 Y U)) ≫ q' = h_step_32614 := by
    rw [Category.assoc]
    exact h_step_8592
  have hβ : (r' ≫ pullback.snd φ (schemeDef_161 Y U)) ≫ (schemeDef_161 Y U ≫ p) = h_step_32614 := by
    have h := of_scheme_lem_92 Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, h_step_7002]
    exact h_step_8592
  have hu1 := hcover k W' V' q' h_step_32614 (r' ≫ pullback.fst φ (schemeDef_161 Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (schemeDef_241 Y U) V' (schemeDef_161 Y U ≫ p) h_step_32614
    (r' ≫ pullback.snd φ (schemeDef_161 Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have h_step_51239 : (r' ≫ pullback.fst φ (schemeDef_161 Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (schemeDef_161 Y U)) ≫ schemeDef_161 Y U := by
    simp only [Category.assoc]
    exact of_scheme_lem_92 Y U W' φ V' r'
  have hfin : AuxNs1146 ((r' ≫ pullback.fst φ (schemeDef_161 Y U)) ≫ φ)
      (R k V' h_step_32614) B := by
    rw [h_step_51239]
    exact hu2.comp hB
  exact of_scheme_lem_74 φ (r' ≫ pullback.fst φ (schemeDef_161 Y U))
    (R k W' q') B (R k V' h_step_32614) hu1 hfin

end AuxNs6572

end
