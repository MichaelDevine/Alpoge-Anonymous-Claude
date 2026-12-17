import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheaf3
import Reductions.Scheme.SchemeSheafContinuousIff
import Reductions.Scheme.SchemeComapLe
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafComapLt
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3126

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {S S' : AuxNs3914 k Y aux_sym_9633}

theorem aux_le_lem_5290 (P : AuxNs3126 S S') {i : ℕ} (hi : i ≤ S.aux_sym_272) : i ≤ S'.aux_sym_272 := by
  rw [← P.aux_sym_8592]; exact hi

theorem aux_lt_lem_190 (P : AuxNs3126 S S') {i : ℕ} (hi : i < S.aux_sym_272) : i < S'.aux_sym_272 := by
  rw [← P.aux_sym_8592]; exact hi

private def auxDef_5388 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] :
    ∀ i : ℕ, i ≤ S'.aux_sym_272 → (S.schemeDef_44 i ≅ S'.schemeDef_44 i) := fun i =>
  Nat.rec (motive := fun n => n ≤ S'.aux_sym_272 → (S.schemeDef_44 n ≅ S'.schemeDef_44 n))
    (fun _ => eqToIso (S.scheme_eq_lem_93.trans S'.scheme_eq_lem_93.symm))
    (fun n ih hn => coprod.mapIso (ih (Nat.le_of_succ_le hn))
      (P.auxDef_9679 n (lt_of_lt_of_le (Nat.lt_succ_self n) hn))) i

theorem aux_le_lem_5652 (P : AuxNs3126 S S')
    [AlgebraicGeometry.IsReduced Y] :
    ∃ e : ∀ i : ℕ, i ≤ S'.aux_sym_272 → (S.schemeDef_44 i ≅ S'.schemeDef_44 i),
      (∀ h : (0 : ℕ) ≤ S'.aux_sym_272,
          (e 0 h).hom = eqToHom (S.scheme_eq_lem_93.trans S'.scheme_eq_lem_93.symm)) ∧
      (∀ (i : ℕ) (hi : i < S'.aux_sym_272),
          S.auxDef_11066 i ≫ (e (i + 1) hi).hom = (e i hi.le).hom ≫ S'.auxDef_11066 i) ∧
      (∀ (i : ℕ) (hi : i < S'.aux_sym_272),
          S.auxDef_5843 i ≫ (e (i + 1) hi).hom =
            (P.auxDef_9679 i hi).hom ≫ S'.auxDef_5843 i) := by
  refine ⟨auxDef_5388 P, fun _ => rfl, ?_, ?_⟩
  · intro i hi
    show (coprod.inl : S.schemeDef_44 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i) ≫
        coprod.map (auxDef_5388 P i hi.le).hom (P.auxDef_9679 i hi).hom =
      (auxDef_5388 P i hi.le).hom ≫
        (coprod.inl : S'.schemeDef_44 i ⟶ S'.schemeDef_44 i ⨿ S'.schemeDef_137 i)
    simp
  · intro i hi
    show (coprod.inr : S.schemeDef_137 i ⟶ S.schemeDef_44 i ⨿ S.schemeDef_137 i) ≫
        coprod.map (auxDef_5388 P i hi.le).hom (P.auxDef_9679 i hi).hom =
      (P.auxDef_9679 i hi).hom ≫
        (coprod.inr : S'.schemeDef_137 i ⟶ S'.schemeDef_44 i ⨿ S'.schemeDef_137 i)
    simp

def auxDef_478 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.aux_sym_272) : S.schemeDef_44 i ≅ S'.schemeDef_44 i :=
  P.aux_le_lem_5652.choose i hi

theorem aux_lem_26818 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y]
    (h : (0 : ℕ) ≤ S'.aux_sym_272) :
    (P.auxDef_478 0 h).hom =
      eqToHom (S.scheme_eq_lem_93.trans S'.scheme_eq_lem_93.symm) :=
  P.aux_le_lem_5652.choose_spec.1 h

@[reassoc]
theorem aux_lem_19722 (P : AuxNs3126 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.aux_sym_272) :
    S.auxDef_11066 i ≫ (P.auxDef_478 (i + 1) hi).hom =
      (P.auxDef_478 i hi.le).hom ≫ S'.auxDef_11066 i :=
  P.aux_le_lem_5652.choose_spec.2.1 i hi

@[reassoc]
theorem aux_lem_14261 (P : AuxNs3126 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.aux_sym_272) :
    S.auxDef_5843 i ≫ (P.auxDef_478 (i + 1) hi).hom =
      (P.auxDef_9679 i hi).hom ≫ S'.auxDef_5843 i :=
  P.aux_le_lem_5652.choose_spec.2.2 i hi

def auxDef_6504 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.aux_sym_272) : S.schemeDef_216 i ≅ S'.schemeDef_216 i :=
  coprod.mapIso (P.auxDef_11731 i hi) (P.auxDef_478 i hi)

theorem aux_lem_23583 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.aux_sym_272) :
    (P.auxDef_6504 i hi).hom =
      coprod.map (P.auxDef_11731 i hi).hom (P.auxDef_478 i hi).hom := rfl

@[reassoc]
theorem aux_lem_28908 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.aux_sym_272) :
    (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) ≫ (P.auxDef_6504 i hi).hom =
      (P.auxDef_11731 i hi).hom ≫ (coprod.inl : S'.schemeDef_270 i ⟶ S'.schemeDef_216 i) := by
  rw [P.aux_lem_23583 i hi]
  simp

@[reassoc]
theorem aux_lem_3065 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i ≤ S'.aux_sym_272) :
    (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫ (P.auxDef_6504 i hi).hom =
      (P.auxDef_478 i hi).hom ≫ (coprod.inr : S'.schemeDef_44 i ⟶ S'.schemeDef_216 i) := by
  rw [P.aux_lem_23583 i hi]
  simp

private theorem comap_eq_of_scheme_sheaf_lem_86 {A B : Scheme.{u}} (e : A ≅ B) (I : B.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]

private theorem comap_eq_of_scheme_sheaf_lem_104 {A B : Scheme.{u}} (e : A ≅ B) (I : A.IdealSheafData) :
    (I.comap e.inv).comap e.hom = I := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id, Scheme.IdealSheafData.comap_id]

private theorem comap_eq_of_scheme_sheaf_lem_98 {A B A' B' : Scheme.{u}} (eA : A ≅ A') (eB : B ≅ B')
    (u : A ⟶ B) (u' : A' ⟶ B') (hcomm : u ≫ eB.hom = eA.hom ≫ u')
    (J : A'.IdealSheafData) :
    (J.map u').comap eB.hom = (J.comap eA.hom).map u := by
  have hcomm' : u' ≫ eB.inv = eA.inv ≫ u := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hcomm, Category.assoc, eB.hom_inv_id,
      Category.comp_id]
  refine le_antisymm ?_ ?_
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _
      (Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl)
  · have key : ((J.comap eA.hom).map u).comap eB.inv ≤ J.map u' := by
      rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp, hcomm',
        Scheme.IdealSheafData.comap_comp]
      have h2 : (((J.comap eA.hom).map u).comap u).comap eA.inv ≤
          (J.comap eA.hom).comap eA.inv :=
        Scheme.IdealSheafData.comap_mono eA.inv
          (Scheme.IdealSheafData.le_map_iff_comap_le.mp
            (le_rfl : (J.comap eA.hom).map u ≤ (J.comap eA.hom).map u))
      rw [comap_eq_of_scheme_sheaf_lem_86 eA J] at h2
      exact h2
    have h3 : (((J.comap eA.hom).map u).comap eB.inv).comap eB.hom ≤
        (J.map u').comap eB.hom :=
      Scheme.IdealSheafData.comap_mono eB.hom key
    rwa [comap_eq_of_scheme_sheaf_lem_104 eB] at h3

theorem comap_eq_lem_14 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.aux_sym_272) :
    (S'.aux_sym_4984 i).comap (P.auxDef_6504 i hi.le).hom = S.aux_sym_4984 i := by
  have h := comap_eq_of_scheme_sheaf_lem_98 (P.auxDef_11731 i hi.le) (P.auxDef_6504 i hi.le)
      (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)
      (coprod.inl : S'.schemeDef_270 i ⟶ S'.schemeDef_216 i)
      (P.aux_lem_28908 i hi.le) (S'.schemeSheafComapDef_16 i)
  rw [P.comap_eq_lem_32 i hi] at h
  exact h

private theorem aux_eq_lem_11659 (P : AuxNs3126 S S')
    [AlgebraicGeometry.IsReduced Y] (i : ℕ) (hi : i < S'.aux_sym_272) :
    (P.auxDef_6504 (i + 1) hi).hom ≫ S'.aux_sym_275 i
      = S.aux_sym_275 i ≫ (P.auxDef_6504 i hi.le).hom := by
  refine coprod.hom_ext ?_ ?_
  · rw [P.aux_lem_28908_assoc (i + 1) hi, S'.aux_lem_14829 i, S.of_scheme_lem_443 i,
      P.aux_lem_28908 i hi.le]
    exact P.aux_lem_23055_assoc i hi _
  · refine S.eq_of_scheme_lem_465 i ?_ ?_
    · rw [P.aux_lem_3065_assoc (i + 1) hi, P.aux_lem_19722_assoc i hi,
        S'.aux_lem_5279 i, S.of_scheme_lem_484 i,
        P.aux_lem_3065 i hi.le]
    · rw [P.aux_lem_3065_assoc (i + 1) hi, P.aux_lem_14261_assoc i hi,
        S'.aux_lem_14131 i, S.of_scheme_lem_24 i,
        P.aux_lem_28908 i hi.le]
      exact P.aux_eq_lem_14756_assoc i hi _

theorem aux_lem_28192 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.auxDef_5065) (h' : S'.auxDef_5065) :
    (S.auxDef_5174 h).AuxNs202 (S'.auxDef_5174 h') := by
  refine ⟨P.aux_sym_8592, fun i hi => P.auxDef_6504 i (P.aux_le_lem_5290 hi), ?_, ?_, ?_⟩
  · show (P.auxDef_6504 0 (Nat.zero_le _)).hom ≫ S'.auxDef_9786.hom = S.auxDef_9786.hom
    refine coprod.hom_ext ?_ ?_
    · rw [P.aux_lem_28908_assoc 0 (Nat.zero_le _), S'.aux_lem_14827,
        S.aux_lem_14827]
      exact P.aux_eq_lem_2160
    · have hB : IsInitial (S.schemeDef_44 0) := initialIsInitial
      exact hB.hom_ext _ _
  · intro i hi
    rw [aux_eq_lem_9219 S' h' i, aux_eq_lem_9219 S h i]
    exact P.aux_eq_lem_11659 i (P.aux_lt_lem_190 hi)
  · intro i hi
    exact P.comap_eq_lem_14 i (P.aux_lt_lem_190 hi)

theorem aux_lem_7295 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y]
    (h : S.auxDef_5065) (h' : S'.auxDef_5065) :
    (S.auxDef_2053 h).AuxNs202 (S'.auxDef_2053 h') :=
  (P.aux_lem_28192 h h').aux_decl_619

end AuxNs3126

end AuxNs6572

end
