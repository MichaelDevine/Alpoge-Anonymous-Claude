import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafComapEq19
import Reductions.Scheme.SchemeMod10
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafComapLt
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]

namespace AuxNs3914

theorem aux_lem_28249 (S : AuxNs3914 k Y aux_sym_9633) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.auxDef_7032 s a hsa ≫ S.auxDef_11066 a ≫ S.auxDef_7067 hab =
      S.auxDef_7032 s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.aux_eq_lem_13962 s a hsa, S.aux_eq_lem_5315]

theorem aux_lem_2969 (S : AuxNs3914 k Y aux_sym_9633) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.auxDef_5843 a ≫ S.auxDef_7067 hab =
      S.auxDef_7032 a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.aux_eq_lem_13977 a, S.aux_eq_lem_5315]

def auxDef_7951 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) (i : ℕ) :
    S.schemeDef_44 i ⟶ Y :=
  (coprod.inr : S.schemeDef_44 i ⟶ S.schemeDef_216 i) ≫ (S.auxDef_5174 h).aux_sym_535 i

theorem aux_eq_lem_7587 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) (s i : ℕ)
    (hs : s < i) :
    S.auxDef_7032 s i hs ≫ S.auxDef_7951 h i = S.auxDef_10336 s ≫ S.auxDef_8812 s :=
  aux_lem_10210 S h s i hs

theorem aux_eq_lem_10318 (S : AuxNs3914 k Y aux_sym_9633) (h : S.auxDef_5065) (i : ℕ) :
    coprod.desc (S.auxDef_8812 i) (S.auxDef_7951 h i) = (S.auxDef_5174 h).aux_sym_535 i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (aux_lem_7437 S h i).symm
  · rw [coprod.inr_desc]
    rfl

end AuxNs3914

namespace AuxNs2897

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_25553 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_25553]
  {S : AuxNs3914 k Y aux_sym_9633} {S' : AuxNs3914 k' Y' h_step_25553}

theorem aux_lem_29799 (F : AuxNs2897 S S') : AlgebraicGeometry.Flat F.aux_sym_1424 := by
  have hg : AlgebraicGeometry.Flat F.fld_2001 := F.fld_1754
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.fld_2784.flip hg

theorem aux_le_lem_10666 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.fld_1825 j hj

theorem aux_lt_lem_670 (F : AuxNs2897 S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.aux_sym_272) : F.reindex s < F.reindex j :=
  F.aux_lt_lem_304 hsj hj

private theorem aux_le_lem_5281 (F : AuxNs2897 S S') (j : ℕ) (hj : j + 1 ≤ S'.aux_sym_272) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.fld_1825 j (by omega)).le

private theorem aux_lt_lem_322 (F : AuxNs2897 S S') (j : ℕ) (hj : j + 1 ≤ S'.aux_sym_272) :
    F.reindex j < F.reindex (j + 1) :=
  F.fld_1825 j (by omega)

theorem aux_eq_lem_12831 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    F.auxDef_469 j hj ≫ S.auxDef_8812 (F.reindex j) = S'.auxDef_8812 j ≫ F.aux_sym_1424 := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.auxDef_469 j hj ≫ S.auxDef_8812 (F.reindex j)) ≫ S.emb
      = (S'.auxDef_8812 j ≫ F.aux_sym_1424) ≫ S.emb := by
    calc (F.auxDef_469 j hj ≫ S.auxDef_8812 (F.reindex j)) ≫ S.emb
        = F.auxDef_469 j hj ≫ (S.auxDef_8812 (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.auxDef_469 j hj ≫
            (S.auxDef_6486 (F.reindex j) ≫ S.aux_sym_5623.aux_sym_535 (F.reindex j)) := by
            rw [S.aux_eq_lem_5417 (F.reindex j)]
      _ = (F.auxDef_469 j hj ≫ S.auxDef_6486 (F.reindex j)) ≫
            S.aux_sym_5623.aux_sym_535 (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.auxDef_6486 j ≫ F.aux_sym_7692 j hj) ≫ S.aux_sym_5623.aux_sym_535 (F.reindex j) := by
            rw [F.aux_eq_lem_6367 j hj]
      _ = S'.auxDef_6486 j ≫ (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_sym_535 (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.auxDef_6486 j ≫ (S'.aux_sym_5623.aux_sym_535 j ≫ F.fld_2001) := by
            rw [(F.fld_314 j hj).w]
      _ = (S'.auxDef_6486 j ≫ S'.aux_sym_5623.aux_sym_535 j) ≫ F.fld_2001 :=
            (Category.assoc _ _ _).symm
      _ = (S'.auxDef_8812 j ≫ S'.emb) ≫ F.fld_2001 := by rw [S'.aux_eq_lem_5417 j]
      _ = S'.auxDef_8812 j ≫ (S'.emb ≫ F.fld_2001) := Category.assoc _ _ _
      _ = S'.auxDef_8812 j ≫ (F.aux_sym_1424 ≫ S.emb) := by rw [F.fld_2784.w]
      _ = (S'.auxDef_8812 j ≫ F.aux_sym_1424) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem aux_lem_17725 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    IsPullback (F.auxDef_469 j hj) (S'.auxDef_8812 j) (S.auxDef_8812 (F.reindex j))
      F.aux_sym_1424 := by
  have h1 := (F.aux_lem_23693 j hj).paste_vert (F.fld_314 j hj)
  have h2 : IsPullback (F.auxDef_469 j hj) (S'.auxDef_8812 j ≫ S'.emb)
      (S.auxDef_8812 (F.reindex j) ≫ S.emb) F.fld_2001 := by
    rw [S'.aux_eq_lem_5417 j, S.aux_eq_lem_5417 (F.reindex j)]
    exact h1
  exact h2.of_bot (F.aux_eq_lem_12831 j hj) F.fld_2784

theorem of_scheme_lem_157 (F : AuxNs2897 S S') (s : ℕ) (hs : s < S.aux_sym_272)
    (h_step_33004 : ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.schemeDef_137 s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.auxDef_10336 s ≫ S.auxDef_8812 s = p ≫ F.aux_sym_1424) :
    IsEmpty ↥Q := by
  refine F.of_scheme_lem_50 s hs h_step_33004 Q q (p ≫ S'.emb) ?_
  calc q ≫ S.auxDef_10336 s ≫ S.auxDef_6486 s ≫ S.aux_sym_5623.aux_sym_535 s
      = q ≫ S.auxDef_10336 s ≫ S.auxDef_8812 s ≫ S.emb := by rw [S.aux_eq_lem_5417 s]
    _ = (q ≫ S.auxDef_10336 s ≫ S.auxDef_8812 s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.aux_sym_1424) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.aux_sym_1424 ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.fld_2001) := by rw [F.fld_2784.w]
    _ = (p ≫ S'.emb) ≫ F.fld_2001 := (Category.assoc _ _ _).symm

private theorem of_scheme_lem_441 {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem aux_lem_16665 (T : AuxNs3914 k Y aux_sym_9633)
    (hT : T.auxDef_5065) (i : ℕ) :
    T.auxDef_7951 hT (i + 1) =
      coprod.desc (T.auxDef_7951 hT i) (T.auxDef_10336 i ≫ T.auxDef_8812 i) := by
  have hl : T.auxDef_11066 i ≫ T.auxDef_7951 hT (i + 1) = T.auxDef_7951 hT i := by
    refine T.eq_of_scheme_lem_181 i ?_
    intro s hs
    calc T.auxDef_7032 s i hs ≫ T.auxDef_11066 i ≫ T.auxDef_7951 hT (i + 1)
        = (T.auxDef_7032 s i hs ≫ T.auxDef_11066 i) ≫ T.auxDef_7951 hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.auxDef_7032 s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.auxDef_7951 hT (i + 1) := by
          rw [T.aux_eq_lem_13962 s i hs]
      _ = T.auxDef_10336 s ≫ T.auxDef_8812 s :=
          T.aux_eq_lem_7587 hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.auxDef_7032 s i hs ≫ T.auxDef_7951 hT i :=
          (T.aux_eq_lem_7587 hT s i hs).symm
  have hr : T.auxDef_5843 i ≫ T.auxDef_7951 hT (i + 1) = T.auxDef_10336 i ≫ T.auxDef_8812 i := by
    calc T.auxDef_5843 i ≫ T.auxDef_7951 hT (i + 1)
        = T.auxDef_7032 i (i + 1) (Nat.lt_succ_self i) ≫ T.auxDef_7951 hT (i + 1) := by
          rw [T.aux_eq_lem_13977 i]
      _ = T.auxDef_10336 i ≫ T.auxDef_8812 i :=
          T.aux_eq_lem_7587 hT i (i + 1) (Nat.lt_succ_self i)
  refine T.eq_of_scheme_lem_465 i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem scheme_lt_lem_2 (F : AuxNs2897 S S')
    (h : S.auxDef_5065) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.aux_sym_272) →
      (∀ s, s < i → ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.schemeDef_44 i) (p : P ⟶ Y'),
        q ≫ S.auxDef_7951 h i = p ≫ F.aux_sym_1424 → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact of_scheme_lem_441 q
  | succ n ih =>
      intro hlt h_step_33004 P q p hcomm
      have h1 : IsPullback (initial.to (S.schemeDef_44 n)) (initial.to Y')
          (S.auxDef_7951 h n) F.aux_sym_1424 :=
        of_scheme_lem_78 (S.auxDef_7951 h n) F.aux_sym_1424
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => h_step_33004 s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.schemeDef_137 n)) (initial.to Y')
          (S.auxDef_10336 n ≫ S.auxDef_8812 n) F.aux_sym_1424 :=
        of_scheme_lem_78 (S.auxDef_10336 n ≫ S.auxDef_8812 n) F.aux_sym_1424
          (fun Q c d hcd =>
            F.of_scheme_lem_157 n (hlt n (Nat.lt_succ_self n))
              (h_step_33004 n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := of_scheme_lem_19 (initial.to (S.schemeDef_44 n))
        (initial.to (S.schemeDef_137 n)) (initial.to Y') (initial.to Y')
        (S.auxDef_7951 h n) (S.auxDef_10336 n ≫ S.auxDef_8812 n) F.aux_sym_1424 h1 h2
      have hcomm' : q ≫ coprod.desc (S.auxDef_7951 h n) (S.auxDef_10336 n ≫ S.auxDef_8812 n)
          = p ≫ F.aux_sym_1424 :=
        (congrArg (fun t : S.schemeDef_44 (n + 1) ⟶ Y => q ≫ t)
          (aux_lem_16665 S h n)).symm.trans hcomm
      exact of_scheme_lem_441
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem of_scheme_lem_144 (F : AuxNs2897 S S') (h : S.auxDef_5065)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.aux_sym_272)
    (h_step_33004 : ∀ s, s < i → ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.schemeDef_44 i) (p : P ⟶ Y')
    (hcomm : q ≫ S.auxDef_7951 h i = p ≫ F.aux_sym_1424) : IsEmpty ↥P :=
  scheme_lt_lem_2 F h i hlt h_step_33004 P q p hcomm

theorem of_scheme_lem_402 (F : AuxNs2897 S S') (h : S.auxDef_5065)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.aux_sym_272)
    (h_step_33004 : ∀ s, a ≤ s → s < b → ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.schemeDef_44 a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.auxDef_7951 h a) F.aux_sym_1424) :
    IsPullback (q ≫ S.auxDef_7067 hab) p (S.auxDef_7951 h b) F.aux_sym_1424 := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.aux_sym_272) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) →
      IsPullback (q ≫ S.auxDef_7067 hac) p (S.auxDef_7951 h c) F.aux_sym_1424 := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have aux_sym_6294 : S.auxDef_7067 (Nat.le_refl a) = 𝟙 (S.schemeDef_44 a) := S.aux_eq_lem_12476 a
        have h_step_7020 : IsPullback (q ≫ S.auxDef_7067 (Nat.le_refl a)) p
            (S.auxDef_7951 h a) F.aux_sym_1424 := by
          rw [aux_sym_6294, Category.comp_id]
          exact hsq
        exact h_step_7020
    | succ c hac ih =>
        intro h_step_13577 h_step_14303
        have ih' := ih (fun s h1 h2 => h_step_13577 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => h_step_14303 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.aux_sym_272 := h_step_13577 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ c := h_step_14303 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.schemeDef_137 c) (d : Q ⟶ Y'),
            cc ≫ S.auxDef_10336 c ≫ S.auxDef_8812 c = d ≫ F.aux_sym_1424 → IsEmpty Q :=
          fun Q cc d hcomm => F.of_scheme_lem_157 c hc hsk Q cc d hcomm
        have hinl : S.auxDef_11066 c ≫ S.auxDef_7951 h (c + 1) = S.auxDef_7951 h c := by
          show S.auxDef_11066 c ≫ (coprod.inr : S.schemeDef_44 (c + 1) ⟶ S.schemeDef_216 (c + 1)) ≫
              (S.auxDef_5174 h).aux_sym_535 (c + 1) = S.auxDef_7951 h c
          rw [AuxStruct71.aux_eq_lem_14680, aux_eq_lem_9219]
          exact S.of_scheme_lem_484 c ((S.auxDef_5174 h).aux_sym_535 c)
        have hinr : S.auxDef_5843 c ≫ S.auxDef_7951 h (c + 1) =
            S.auxDef_10336 c ≫ S.auxDef_8812 c := by
          have h_step_2030 := S.aux_eq_lem_7587 h c (c + 1) (Nat.lt_succ_self c)
          rw [S.aux_eq_lem_13977 c] at h_step_2030
          exact h_step_2030
        have hdesc : (coprod.desc (S.auxDef_7951 h c) (S.auxDef_10336 c ≫ S.auxDef_8812 c) :
            S.schemeDef_44 c ⨿ S.schemeDef_137 c ⟶ Y) = S.auxDef_7951 h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have aux_sym_6793 : IsPullback ((q ≫ S.auxDef_7067 hac) ≫ S.auxDef_11066 c) p
            (S.auxDef_7951 h (c + 1)) F.aux_sym_1424 := by
          have aux_sym_5242 := of_scheme_lem_331 (q ≫ S.auxDef_7067 hac) p
            (S.auxDef_7951 h c) F.aux_sym_1424 (S.auxDef_10336 c ≫ S.auxDef_8812 c) ih' hF
          rw [hdesc] at aux_sym_5242
          exact aux_sym_5242
        have aux_sym_10764 : S.auxDef_7067 (Nat.le_succ_of_le hac) = S.auxDef_7067 hac ≫ S.auxDef_11066 c :=
          S.aux_eq_lem_7935 hac
        have final : IsPullback (q ≫ S.auxDef_7067 (Nat.le_succ_of_le hac)) p
            (S.auxDef_7951 h (c + 1)) F.aux_sym_1424 := by
          rw [aux_sym_10764, ← Category.assoc]
          exact aux_sym_6793
        exact final
  exact main b hab hlt h_step_33004

theorem aux_lem_31145 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    IsPullback (F.auxDef_4271 j hj) (S'.auxDef_10336 j ≫ S'.auxDef_8812 j)
      (S.auxDef_10336 (F.reindex j) ≫ S.auxDef_8812 (F.reindex j)) F.aux_sym_1424 :=
  (F.aux_lem_19159 j hj).paste_vert (F.aux_lem_17725 j hj.le)

def auxDef_12775 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.aux_sym_272 → (S'.schemeDef_44 j ⟶ S.schemeDef_44 (F.reindex j))
  | 0, _ => eqToHom S'.scheme_eq_lem_93 ≫ initial.to (S.schemeDef_44 (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.aux_eq_lem_15760 j) ≫
        coprod.desc
          (auxDef_12775 F j (Nat.le_of_succ_le hj) ≫ S.auxDef_7067 (F.aux_le_lem_5281 j hj))
          (F.auxDef_4271 j (by omega) ≫
            S.auxDef_7032 (F.reindex j) (F.reindex (j + 1)) (F.aux_lt_lem_322 j hj))

private theorem aux_lem_773 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.aux_sym_272) :
    F.auxDef_12775 (n + 1) hj =
      coprod.desc
        (F.auxDef_12775 n (Nat.le_of_succ_le hj) ≫ S.auxDef_7067 (F.aux_le_lem_5281 n hj))
        (F.auxDef_4271 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.auxDef_7032 (F.reindex n) (F.reindex (n + 1)) (F.aux_lt_lem_322 n hj)) := by
  have h0 : F.auxDef_12775 (n + 1) hj =
      eqToHom (S'.aux_eq_lem_15760 n) ≫
        coprod.desc
          (F.auxDef_12775 n (Nat.le_of_succ_le hj) ≫ S.auxDef_7067 (F.aux_le_lem_5281 n hj))
          (F.auxDef_4271 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.auxDef_7032 (F.reindex n) (F.reindex (n + 1)) (F.aux_lt_lem_322 n hj)) := rfl
  have aux_sym_8526 : eqToHom (S'.aux_eq_lem_15760 n) = 𝟙 (S'.schemeDef_44 (n + 1)) := eqToHom_refl _ _
  rw [h0, aux_sym_8526]
  exact Category.id_comp _

private theorem aux_lem_22113 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.aux_sym_272) :
    S'.auxDef_11066 n ≫ F.auxDef_12775 (n + 1) hj =
      F.auxDef_12775 n (Nat.le_of_succ_le hj) ≫ S.auxDef_7067 (F.aux_le_lem_5281 n hj) := by
  rw [aux_lem_773 F n hj]
  exact coprod.inl_desc _ _

private theorem aux_lem_30586 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.aux_sym_272) :
    S'.auxDef_5843 n ≫ F.auxDef_12775 (n + 1) hj =
      F.auxDef_4271 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.auxDef_7032 (F.reindex n) (F.reindex (n + 1)) (F.aux_lt_lem_322 n hj) := by
  rw [aux_lem_773 F n hj]
  exact coprod.inr_desc _ _

private theorem aux_le_lem_5316 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.aux_sym_272) (s : ℕ) (hs : s < j),
      S'.auxDef_7032 s j hs ≫ F.auxDef_12775 j hj =
        F.auxDef_4271 s (lt_of_lt_of_le hs hj) ≫
          S.auxDef_7032 (F.reindex s) (F.reindex j) (F.aux_lt_lem_670 hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.aux_eq_lem_13962 s n hlt, Category.assoc,
          aux_lem_22113 F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.aux_eq_lem_5315]
      · subst heq
        rw [S'.aux_eq_lem_13977 s, aux_lem_30586 F s hj]

theorem aux_lem_2520 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272)
    (s : ℕ) (hs : s < j) :
    S'.auxDef_7032 s j hs ≫ F.auxDef_12775 j hj =
      F.auxDef_4271 s (lt_of_lt_of_le hs hj) ≫
        S.auxDef_7032 (F.reindex s) (F.reindex j) (F.aux_lt_lem_670 hs hj) :=
  aux_le_lem_5316 F j hj s hs

private theorem aux_lem_21973 (T : AuxNs3914 k Y aux_sym_9633) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.schemeDef_44 c ⟶ T.schemeDef_44 c ⨿ T.schemeDef_137 c) ≫ T.auxDef_7067 hcb =
      T.auxDef_7067 (Nat.le_of_succ_le hcb) := by
  refine T.eq_of_scheme_lem_181 c (fun s hs => ?_)
  have h1 := T.aux_lem_28249 s c b hs hcb
  have h2 := T.aux_eq_lem_5315 hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem aux_lem_14307 (T : AuxNs3914 k Y aux_sym_9633) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.schemeDef_137 c ⟶ T.schemeDef_44 c ⨿ T.schemeDef_137 c) ≫ T.auxDef_7067 hcb =
      T.auxDef_7032 c b hcb :=
  T.aux_lem_2969 c b hcb

private theorem of_scheme_lem_84 {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem of_scheme_lem_151 {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem of_scheme_lem_44 {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem aux_lem_32983 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.auxDef_5065) (h' : S'.auxDef_5065) (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    IsPullback (F.auxDef_12775 j hj) (S'.auxDef_7951 h' j)
      (S.auxDef_7951 h (F.reindex j)) F.aux_sym_1424 := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.aux_sym_272),
      IsPullback (F.auxDef_12775 m hm) (S'.auxDef_7951 h' m)
        (S.auxDef_7951 h (F.reindex m)) F.aux_sym_1424 := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.schemeDef_44 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.aux_sym_272 := F.aux_le_lem_2108 (Nat.zero_le S'.aux_sym_272)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.schemeDef_44 (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.auxDef_7951 h (F.reindex 0) = b ≫ F.aux_sym_1424 → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.of_scheme_lem_144 h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.aux_ne_lem_241 s hs j' hj') P a b hcomm
        have hpb :=
          of_scheme_lem_78 (S.auxDef_7951 h (F.reindex 0)) F.aux_sym_1424 hempty
        have e1 : F.auxDef_12775 0 hm = initial.to (S.schemeDef_44 (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.auxDef_7951 h' 0 = initial.to Y' := hI.hom_ext _ _
        exact of_scheme_lem_151 e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.aux_sym_272 := Nat.le_of_succ_le hm
        have hnlt : n < S'.aux_sym_272 := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.fld_1825 n hnlt
        have hlen : F.reindex (n + 1) ≤ S.aux_sym_272 := F.aux_le_lem_2108 hm
        have hcop := of_scheme_lem_19 (F.auxDef_12775 n hn)
          (F.auxDef_4271 n hnlt) (S'.auxDef_7951 h' n) (S'.auxDef_10336 n ≫ S'.auxDef_8812 n)
          (S.auxDef_7951 h (F.reindex n))
          (S.auxDef_10336 (F.reindex n) ≫ S.auxDef_8812 (F.reindex n)) F.aux_sym_1424 (ih hn)
          (F.aux_lem_31145 n hnlt)
        have h_step_53324 : IsPullback
            (coprod.map (F.auxDef_12775 n hn) (F.auxDef_4271 n hnlt))
            (S'.auxDef_7951 h' (n + 1)) (S.auxDef_7951 h (F.reindex n + 1)) F.aux_sym_1424 :=
          of_scheme_lem_44 (aux_lem_16665 S' h' n)
            (aux_lem_16665 S h (F.reindex n)) hcop
        have aux_sym_5024 := F.of_scheme_lem_402 h hab
          (fun s _ aux_sym_4074 => lt_of_lt_of_le aux_sym_4074 hlen)
          (fun s hs1 aux_sym_4074 j' hj' => F.aux_ne_lem_27 n hnlt s (by omega) aux_sym_4074 j' hj')
          (coprod.map (F.auxDef_12775 n hn) (F.auxDef_4271 n hnlt))
          (S'.auxDef_7951 h' (n + 1)) h_step_53324
        have hE : F.auxDef_12775 (n + 1) hm =
            coprod.map (F.auxDef_12775 n hn) (F.auxDef_4271 n hnlt) ≫
              S.auxDef_7067 hab := by
          refine S'.eq_of_scheme_lem_465 n ?_ ?_
          · exact (aux_lem_22113 F n hm).trans
              ((coprod.inl_map_assoc (F.auxDef_12775 n hn)
                  (F.auxDef_4271 n hnlt) (S.auxDef_7067 hab)).trans
                (congrArg
                  (fun t : (S.schemeDef_44 (F.reindex n) ⟶ S.schemeDef_44 (F.reindex (n + 1))) =>
                    F.auxDef_12775 n hn ≫ t)
                  (aux_lem_21973 S hab))).symm
          · exact (aux_lem_30586 F n hm).trans
              ((coprod.inr_map_assoc (F.auxDef_12775 n hn)
                  (F.auxDef_4271 n hnlt) (S.auxDef_7067 hab)).trans
                (congrArg
                  (fun t : (S.schemeDef_137 (F.reindex n) ⟶ S.schemeDef_44 (F.reindex (n + 1))) =>
                    F.auxDef_4271 n hnlt ≫ t)
                  (aux_lem_14307 S hab))).symm
        exact of_scheme_lem_84 hE aux_sym_5024
  exact main j hj

def auxDef_5447 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    S'.schemeDef_216 j ⟶ S.schemeDef_216 (F.reindex j) :=
  coprod.map (F.auxDef_469 j hj) (F.auxDef_12775 j hj)

theorem aux_eq_lem_15230 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    F.auxDef_5447 j hj = coprod.map (F.auxDef_469 j hj) (F.auxDef_12775 j hj) := rfl

theorem aux_lem_19668 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    (coprod.inl : S'.schemeDef_270 j ⟶ S'.schemeDef_216 j) ≫ F.auxDef_5447 j hj =
      F.auxDef_469 j hj ≫
        (coprod.inl : S.schemeDef_270 (F.reindex j) ⟶ S.schemeDef_216 (F.reindex j)) := by
  simp [AuxNs2897.auxDef_5447]

theorem aux_lem_12756 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272)
    (s : ℕ) (hs : s < j) :
    S'.auxDef_7032 s j hs ≫ (coprod.inr : S'.schemeDef_44 j ⟶ S'.schemeDef_216 j) ≫
        F.auxDef_5447 j hj =
      F.auxDef_4271 s (lt_of_lt_of_le hs hj) ≫
        S.auxDef_7032 (F.reindex s) (F.reindex j) (F.aux_lt_lem_670 hs hj) ≫
          (coprod.inr : S.schemeDef_44 (F.reindex j) ⟶ S.schemeDef_216 (F.reindex j)) := by
  rw [F.aux_eq_lem_15230 j hj, coprod.inr_map, ← Category.assoc,
    F.aux_lem_2520 j hj s hs, Category.assoc]

theorem aux_lem_27950 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.auxDef_5065) (h' : S'.auxDef_5065)
    (j : ℕ) (hj : j ≤ S'.aux_sym_272) : AlgebraicGeometry.Flat (F.auxDef_5447 j hj) := by
  have hsq := of_scheme_lem_19 (F.auxDef_469 j hj) (F.auxDef_12775 j hj)
    (S'.auxDef_8812 j) (S'.auxDef_7951 h' j) (S.auxDef_8812 (F.reindex j))
    (S.auxDef_7951 h (F.reindex j)) F.aux_sym_1424 (F.aux_lem_17725 j hj)
    (F.aux_lem_32983 h h' j hj)
  have aux_sym_10493 : AlgebraicGeometry.Flat F.aux_sym_1424 := F.aux_lem_29799
  rw [F.aux_eq_lem_15230 j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip aux_sym_10493

theorem aux_lem_14140 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.auxDef_5065) (h' : S'.auxDef_5065)
    (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    IsPullback (F.auxDef_5447 j hj) ((S'.auxDef_5174 h').aux_sym_535 j)
      ((S.auxDef_5174 h).aux_sym_535 (F.reindex j)) F.aux_sym_1424 := by
  have key := of_scheme_lem_19 (F.auxDef_469 j hj)
    (F.auxDef_12775 j hj) (S'.auxDef_8812 j) (S'.auxDef_7951 h' j)
    (S.auxDef_8812 (F.reindex j)) (S.auxDef_7951 h (F.reindex j)) F.aux_sym_1424
    (F.aux_lem_17725 j hj) (F.aux_lem_32983 h h' j hj)
  rw [S'.aux_eq_lem_10318 h' j, S.aux_eq_lem_10318 h (F.reindex j)] at key
  rw [F.aux_eq_lem_15230 j hj]
  exact key

end AuxNs2897

end AuxNs6572

end
