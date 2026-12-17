import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafComapEq17
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafComapLt
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeSheafDef_51 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem eq_of_scheme_sheaf_lem_379 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (schemeSheafDef_51 h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [schemeSheafDef_51]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

structure AuxNs3126 (S S' : AuxNs3914 k Y aux_sym_9633) where
  fld_2001 : S.aux_sym_2645 ⟶ S'.aux_sym_2645
  fld_2273 : AlgebraicGeometry.IsClosedImmersion fld_2001
  fld_2711 : S.emb ≫ fld_2001 = S'.emb
  aux_sym_8592 : S.aux_sym_272 = S'.aux_sym_272
  aux_sym_7692 : ∀ i : ℕ, i ≤ S'.aux_sym_272 → (S.aux_sym_217 i ⟶ S'.aux_sym_217 i)
  h_step_49157 :
    ∀ (i : ℕ) (hi : i ≤ S'.aux_sym_272), AlgebraicGeometry.IsClosedImmersion (aux_sym_7692 i hi)
  h_step_2140 :
    aux_sym_7692 0 (Nat.zero_le _) ≫ S'.aux_sym_5623.isoZero.hom =
      S.aux_sym_5623.isoZero.hom ≫ fld_2001
  h_step_43342 :
    ∀ (i : ℕ) (hi : i < S'.aux_sym_272),
      aux_sym_7692 (i + 1) hi ≫ S'.aux_sym_771 i = S.aux_sym_771 i ≫ aux_sym_7692 i hi.le
  h_step_20678 :
    ∀ (i : ℕ) (hi : i < S'.aux_sym_272),
      S'.sheafDef_18 i = schemeSheafDef_75 (aux_sym_7692 i hi.le) (S.sheafDef_18 i)
  h_step_13114 :
    ∀ (i : ℕ) (hi : i < S'.aux_sym_272),
      (aux_sym_7692 (i + 1) hi).ker =
        schemeSheafDef_9 (S'.aux_sym_771 i) (S'.sheafDef_18 i) (aux_sym_7692 i hi.le).ker

namespace AuxNs3126

section Basic

variable {S S' : AuxNs3914 k Y aux_sym_9633}

instance h_step_32366 (P : AuxNs3126 S S') :
    AlgebraicGeometry.IsClosedImmersion P.fld_2001 :=
  P.fld_2273

instance h_step_49121 (P : AuxNs3126 S S') (i : ℕ) (hi : i ≤ S'.aux_sym_272) :
    AlgebraicGeometry.IsClosedImmersion (P.aux_sym_7692 i hi) :=
  P.h_step_49157 i hi

theorem aux_le_lem_1221 (P : AuxNs3126 S S') {i : ℕ} (hi : i ≤ S'.aux_sym_272) : i ≤ S.aux_sym_272 :=
  hi.trans_eq P.aux_sym_8592.symm

end Basic

section h_step_46918

variable (S S' : AuxNs3914 k Y aux_sym_9633) (f : S.aux_sym_2645 ⟶ S'.aux_sym_2645)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem aux_lem_32534
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) (i : ℕ) (hi : i ≤ S'.aux_sym_272) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem aux_lem_6540
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) :
    h.2.choose 0 ((Nat.zero_le S'.aux_sym_272).trans_eq h.1.symm) ≫ S'.aux_sym_5623.isoZero.hom =
      S.aux_sym_5623.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem aux_lem_13054
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) (i : ℕ) (hi : i < S'.aux_sym_272) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.aux_sym_771 i =
      S.aux_sym_771 i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem aux_lem_7120
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) (i : ℕ) (hi : i < S'.aux_sym_272) :
    S'.sheafDef_18 i =
      schemeSheafDef_75 (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.sheafDef_18 i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem aux_lem_27001
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) (i : ℕ) (hi : i < S'.aux_sym_272) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      schemeSheafDef_9 (S'.aux_sym_771 i) (S'.sheafDef_18 i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def auxDef_6658 (h_step_13798 : S.emb ≫ f = S'.emb)
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) : AuxNs3126 S S' where
  fld_2001 := f
  fld_2273 := inferInstance
  fld_2711 := h_step_13798
  aux_sym_8592 := h.1
  aux_sym_7692 := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  h_step_49157 := fun i hi => aux_lem_32534 S S' f h i hi
  h_step_2140 := aux_lem_6540 S S' f h
  h_step_43342 := fun i hi => aux_lem_13054 S S' f h i hi
  h_step_20678 := fun i hi => aux_lem_7120 S S' f h i hi
  h_step_13114 := fun i hi => aux_lem_27001 S S' f h i hi

theorem aux_eq_lem_9417 (h_step_13798 : S.emb ≫ f = S'.emb)
    (h : AuxNs6746 f S.aux_sym_5623 S'.aux_sym_5623) :
    (auxDef_6658 S S' f h_step_13798 h).fld_2001 = f := rfl

end h_step_46918

section complexDef_156

variable {S S' : AuxNs3914 k Y aux_sym_9633}

private theorem aux_le_lem_4134 {T T' : AuxNs3914 k Y aux_sym_9633}
    (P : AuxNs3126 T T') (i : ℕ) :
    ∀ hi : i ≤ T'.aux_sym_272, (T.schemeSheafDef_64 i).map (P.aux_sym_7692 i hi) = T'.schemeSheafDef_64 i := by
  induction i with
  | zero =>
    intro hi
    have key : T.aux_sym_5623.isoZero.inv ≫ P.aux_sym_7692 0 hi
        = P.fld_2001 ≫ T'.aux_sym_5623.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.h_step_2140, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.aux_sym_5623.isoZero.inv) ≫ P.aux_sym_7692 0 hi
        = T'.emb ≫ T'.aux_sym_5623.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.fld_2711]
    rw [AuxNs3914.scheme_eq_lem_71, AuxNs3914.scheme_eq_lem_71, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.aux_sym_272 := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.aux_sym_217 (n + 1)) :=
      T.aux_lem_28306 (n + 1) (P.aux_le_lem_1221 hi)
    have : AlgebraicGeometry.IsNoetherian (T'.aux_sym_217 (n + 1)) :=
      T'.aux_lem_28306 (n + 1) hi
    have hsq : P.aux_sym_7692 (n + 1) hi ≫ T'.aux_sym_771 n = T.aux_sym_771 n ≫ P.aux_sym_7692 n hn.le :=
      P.h_step_43342 n hn
    have h_step_12407 : (T.sheafDef_18 n).map (P.aux_sym_7692 n hn.le) = T'.sheafDef_18 n := by
      rw [scheme_eq_of_sheaf_lem_4, P.h_step_20678 n hn, eq_of_scheme_sheaf_lem_244]
    have aux_sym_5181 : Scheme.Hom.ker (P.aux_sym_7692 (n + 1) hi)
        = schemeSheafDef_9 (T'.aux_sym_771 n) ((T.sheafDef_18 n).map (P.aux_sym_7692 n hn.le))
            (Scheme.Hom.ker (P.aux_sym_7692 n hn.le)) := by
      rw [h_step_12407]
      exact P.h_step_13114 n hn
    have h_step_7688 := eq_of_scheme_sheaf_lem_347 (P.aux_sym_7692 n hn.le)
      (T.sheafDef_18 n) (T.schemeSheafDef_64 n) (T.aux_sym_771 n) (T'.aux_sym_771 n)
      (P.aux_sym_7692 (n + 1) hi) hsq aux_sym_5181
    rw [AuxNs3914.aux_lem_19058, AuxNs3914.aux_lem_19058, h_step_7688, ih hn.le, h_step_12407]

theorem aux_eq_lem_4245 (P : AuxNs3126 S S') (i : ℕ) (hi : i ≤ S'.aux_sym_272) :
    ∃ e : S.schemeDef_270 i ≅ S'.schemeDef_270 i,
      e.hom ≫ S'.auxDef_6486 i = S.auxDef_6486 i ≫ P.aux_sym_7692 i hi := by
  have aux_sym_5060 := aux_le_lem_4134 P i hi
  have hA : Scheme.Hom.ker (S.auxDef_6486 i) = S.schemeSheafDef_64 i := by
    rw [S.aux_eq_lem_14329]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.auxDef_6486 i) = S'.schemeSheafDef_64 i := by
    rw [S'.aux_eq_lem_14329]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.auxDef_6486 i ≫ P.aux_sym_7692 i hi) := inferInstance
  have aux_sym_5181 : Scheme.Hom.ker (S'.auxDef_6486 i) = Scheme.Hom.ker (S.auxDef_6486 i ≫ P.aux_sym_7692 i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', aux_sym_5060]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.auxDef_6486 i)
    (S.auxDef_6486 i ≫ P.aux_sym_7692 i hi) aux_sym_5181
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.auxDef_6486 i)
    (S.auxDef_6486 i ≫ P.aux_sym_7692 i hi) (le_of_eq aux_sym_5181)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def auxDef_11731 (P : AuxNs3126 S S') (i : ℕ) (hi : i ≤ S'.aux_sym_272) :
    S.schemeDef_270 i ≅ S'.schemeDef_270 i :=
  (P.aux_eq_lem_4245 i hi).choose

@[reassoc (attr := simp)]
theorem aux_eq_lem_9368 (P : AuxNs3126 S S') (i : ℕ) (hi : i ≤ S'.aux_sym_272) :
    (P.auxDef_11731 i hi).hom ≫ S'.auxDef_6486 i = S.auxDef_6486 i ≫ P.aux_sym_7692 i hi :=
  (P.aux_eq_lem_4245 i hi).choose_spec

@[reassoc]
theorem aux_lem_23055 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (P.auxDef_11731 (i + 1) hi).hom ≫ S'.auxDef_9120 i =
      S.auxDef_9120 i ≫ (P.auxDef_11731 i hi.le).hom := by
  have hmono : Mono (S'.auxDef_6486 i) := by
    rw [AuxNs3914.aux_eq_lem_14329]
    infer_instance
  rw [← cancel_mono (S'.auxDef_6486 i)]
  simp only [Category.assoc]
  rw [aux_eq_lem_9368 P i hi.le, AuxNs3914.aux_eq_lem_12530 S' i, ← Category.assoc,
    aux_eq_lem_9368 P (i + 1) hi, Category.assoc, P.h_step_43342 i hi,
    ← Category.assoc, ← AuxNs3914.aux_eq_lem_12530 S i, Category.assoc]

theorem aux_eq_lem_2160 (P : AuxNs3126 S S') :
    (P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ S'.auxDef_11756.hom = S.auxDef_11756.hom := by
  have key : ((P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ S'.auxDef_11756.hom) ≫ S'.emb
      = S.auxDef_11756.hom ≫ S'.emb := by
    calc ((P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ S'.auxDef_11756.hom) ≫ S'.emb
        = (P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ (S'.auxDef_11756.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ (S'.auxDef_6486 0 ≫ S'.aux_sym_5623.isoZero.hom) := by
          rw [S'.aux_eq_lem_4624]
      _ = ((P.auxDef_11731 0 (Nat.zero_le _)).hom ≫ S'.auxDef_6486 0) ≫ S'.aux_sym_5623.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.auxDef_6486 0 ≫ P.aux_sym_7692 0 (Nat.zero_le _)) ≫ S'.aux_sym_5623.isoZero.hom := by
          rw [P.aux_eq_lem_9368 0 (Nat.zero_le _)]
      _ = S.auxDef_6486 0 ≫ (P.aux_sym_7692 0 (Nat.zero_le _) ≫ S'.aux_sym_5623.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.auxDef_6486 0 ≫ (S.aux_sym_5623.isoZero.hom ≫ P.fld_2001) := by
          rw [P.h_step_2140]
      _ = (S.auxDef_6486 0 ≫ S.aux_sym_5623.isoZero.hom) ≫ P.fld_2001 := by
          rw [Category.assoc]
      _ = (S.auxDef_11756.hom ≫ S.emb) ≫ P.fld_2001 := by
          rw [S.aux_eq_lem_4624]
      _ = S.auxDef_11756.hom ≫ (S.emb ≫ P.fld_2001) := by
          rw [Category.assoc]
      _ = S.auxDef_11756.hom ≫ S'.emb := by
          rw [P.fld_2711]
  exact (cancel_mono S'.emb).mp key

private theorem subset_of_scheme_lem_2 {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem scheme_eq_lem_8 {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have aux_sym_5181 : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (subset_of_scheme_lem_2 _ h (le_of_eq aux_sym_5181.symm))
    (subset_of_scheme_lem_2 h _ (le_of_eq aux_sym_5181))

theorem aux_lem_30555 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    ((S'.sheafDef_18 i).support : Set ↥(S'.aux_sym_217 i)) =
      ⇑(P.aux_sym_7692 i hi.le) '' ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i)) := by
  have aux_sym_5952 := P.h_step_20678 i hi
  rw [eq_of_scheme_sheaf_lem_244] at aux_sym_5952
  have hI : ((S.sheafDef_18 i).support : Set ↥(S.aux_sym_217 i))
      = Set.range ⇑((S.sheafDef_18 i).subschemeι) := by
    have h2 := scheme_eq_lem_8 ((S.sheafDef_18 i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.sheafDef_18 i).subschemeι ≫ P.aux_sym_7692 i hi.le)
      = ⇑(P.aux_sym_7692 i hi.le) ∘ ⇑((S.sheafDef_18 i).subschemeι) := rfl
  rw [aux_sym_5952, scheme_eq_lem_8, hI, hcomp, Set.range_comp]

end complexDef_156

end AuxNs3126

end AuxNs6572

end
