import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart77
import Reductions.SchemesCurves.SchemesCurvesNs936AbsSchemeScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936Abs292
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

namespace SchemesCurvesNs560

theorem schemes_curves_eq_lem_3416 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (s a b : ℕ)
    (hsa : s < a) (hab : a + 1 ≤ b) :
    S.absDef_292 s a hsa ≫ S.schemesCurvesDef_690 a ≫ S.schemesCurvesDef_466 hab =
      S.absDef_292 s b (lt_of_lt_of_le hsa (le_trans (Nat.le_succ a) hab)) := by
  rw [← Category.assoc, ← S.schemes_curves_eq_lem_3384 s a hsa, S.schemes_curves_eq_lem_1310]

theorem schemes_curves_eq_lem_356 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (a b : ℕ) (hab : a + 1 ≤ b) :
    S.schemesCurvesDef_388 a ≫ S.schemesCurvesDef_466 hab =
      S.absDef_292 a b (lt_of_lt_of_le (Nat.lt_succ_self a) hab) := by
  rw [← S.schemes_curves_eq_lem_3390 a, S.schemes_curves_eq_lem_1310]

def schemesCurvesDef_518 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) (i : ℕ) :
    S.schemeDef_40 i ⟶ Y :=
  (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i

theorem schemes_curves_eq_lem_1882 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) (s i : ℕ)
    (hs : s < i) :
    S.absDef_292 s i hs ≫ S.schemesCurvesDef_518 h i = S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s :=
  schemes_curves_eq_lem_1256 S h s i hs

theorem schemes_curves_eq_lem_2544 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8) (i : ℕ) :
    coprod.desc (S.schemesCurvesDef_552 i) (S.schemesCurvesDef_518 h i) = (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (schemes_curves_eq_lem_900 S h i).symm
  · rw [coprod.inr_desc]
    rfl

end SchemesCurvesNs560

namespace SchemesCurvesNs406

variable {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_hyp_28916 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_28916]
  {S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} {S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916}

theorem schemes_curves_eq_lem_3660 (F : SchemesCurvesNs406 S S') : AlgebraicGeometry.Flat F.artinGaloisDef_238 := by
  have hg : AlgebraicGeometry.Flat F.val_fld_4550 := F.val_fld_3992
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback F.val_fld_6294.flip hg

theorem schemes_curves_le_lem_468 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    F.reindex j + 1 ≤ F.reindex (j + 1) :=
  F.prop_fld_1446 j hj

theorem schemes_curves_lt_lem_78 (F : SchemesCurvesNs406 S S') {s j : ℕ} (hsj : s < j)
    (hj : j ≤ S'.mvpolyPolySuppDef) : F.reindex s < F.reindex j :=
  F.schemes_curves_lt_lem_34 hsj hj

private theorem schemes_curves_le_lem_224 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j + 1 ≤ S'.mvpolyPolySuppDef) :
    F.reindex j ≤ F.reindex (j + 1) :=
  (F.prop_fld_1446 j (by omega)).le

private theorem schemes_curves_lt_lem_38 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j + 1 ≤ S'.mvpolyPolySuppDef) :
    F.reindex j < F.reindex (j + 1) :=
  F.prop_fld_1446 j (by omega)

theorem schemes_curves_eq_lem_3160 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    F.schemesCurvesDef_54 j hj ≫ S.schemesCurvesDef_552 (F.reindex j) = S'.schemesCurvesDef_552 j ≫ F.artinGaloisDef_238 := by
  have : CategoryTheory.Mono S.emb := inferInstance
  have key : (F.schemesCurvesDef_54 j hj ≫ S.schemesCurvesDef_552 (F.reindex j)) ≫ S.emb
      = (S'.schemesCurvesDef_552 j ≫ F.artinGaloisDef_238) ≫ S.emb := by
    calc (F.schemesCurvesDef_54 j hj ≫ S.schemesCurvesDef_552 (F.reindex j)) ≫ S.emb
        = F.schemesCurvesDef_54 j hj ≫ (S.schemesCurvesDef_552 (F.reindex j) ≫ S.emb) := Category.assoc _ _ _
      _ = F.schemesCurvesDef_54 j hj ≫
            (S.IsSchemesCurvesLePred14 (F.reindex j) ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 (F.reindex j)) := by
            rw [S.schemes_curves_eq_lem_1346 (F.reindex j)]
      _ = (F.schemesCurvesDef_54 j hj ≫ S.IsSchemesCurvesLePred14 (F.reindex j)) ≫
            S.schemesCurvesDef_470.schemesCurvesDef_52 (F.reindex j) := (Category.assoc _ _ _).symm
      _ = (S'.IsSchemesCurvesLePred14 j ≫ F.matrixDef_676 j hj) ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 (F.reindex j) := by
            rw [F.schemes_curves_eq_lem_1564 j hj]
      _ = S'.IsSchemesCurvesLePred14 j ≫ (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 (F.reindex j)) :=
            Category.assoc _ _ _
      _ = S'.IsSchemesCurvesLePred14 j ≫ (S'.schemesCurvesDef_470.schemesCurvesDef_52 j ≫ F.val_fld_4550) := by
            rw [(F.prop_fld_244 j hj).w]
      _ = (S'.IsSchemesCurvesLePred14 j ≫ S'.schemesCurvesDef_470.schemesCurvesDef_52 j) ≫ F.val_fld_4550 :=
            (Category.assoc _ _ _).symm
      _ = (S'.schemesCurvesDef_552 j ≫ S'.emb) ≫ F.val_fld_4550 := by rw [S'.schemes_curves_eq_lem_1346 j]
      _ = S'.schemesCurvesDef_552 j ≫ (S'.emb ≫ F.val_fld_4550) := Category.assoc _ _ _
      _ = S'.schemesCurvesDef_552 j ≫ (F.artinGaloisDef_238 ≫ S.emb) := by rw [F.val_fld_6294.w]
      _ = (S'.schemesCurvesDef_552 j ≫ F.artinGaloisDef_238) ≫ S.emb := (Category.assoc _ _ _).symm
  exact (cancel_mono S.emb).mp key

theorem schemes_curves_prop_lem_854 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    IsPullback (F.schemesCurvesDef_54 j hj) (S'.schemesCurvesDef_552 j) (S.schemesCurvesDef_552 (F.reindex j))
      F.artinGaloisDef_238 := by
  have h1 := (F.schemes_curves_prop_lem_1170 j hj).paste_vert (F.prop_fld_244 j hj)
  have h2 : IsPullback (F.schemesCurvesDef_54 j hj) (S'.schemesCurvesDef_552 j ≫ S'.emb)
      (S.schemesCurvesDef_552 (F.reindex j) ≫ S.emb) F.val_fld_4550 := by
    rw [S'.schemes_curves_eq_lem_1346 j, S.schemes_curves_eq_lem_1346 (F.reindex j)]
    exact h1
  exact h2.of_bot (F.schemes_curves_eq_lem_3160 j hj) F.val_fld_6294

theorem schemes_curves_prop_of_scheme_lem_278 (F : SchemesCurvesNs406 S S') (s : ℕ) (hs : s < S.mvpolyPolySuppDef)
    (h_ne_hyp_274 : ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) (Q : Scheme.{u}) (q : Q ⟶ S.schemeDef_120 s)
    (p : Q ⟶ Y') (hcomm : q ≫ S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s = p ≫ F.artinGaloisDef_238) :
    IsEmpty ↥Q := by
  refine F.schemes_curves_prop_of_scheme_lem_90 s hs h_ne_hyp_274 Q q (p ≫ S'.emb) ?_
  calc q ≫ S.schemesCurvesDef_642 s ≫ S.IsSchemesCurvesLePred14 s ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 s
      = q ≫ S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s ≫ S.emb := by rw [S.schemes_curves_eq_lem_1346 s]
    _ = (q ≫ S.schemesCurvesDef_642 s ≫ S.schemesCurvesDef_552 s) ≫ S.emb := by simp only [Category.assoc]
    _ = (p ≫ F.artinGaloisDef_238) ≫ S.emb := by rw [hcomm]
    _ = p ≫ (F.artinGaloisDef_238 ≫ S.emb) := Category.assoc _ _ _
    _ = p ≫ (S'.emb ≫ F.val_fld_4550) := by rw [F.val_fld_6294.w]
    _ = (p ≫ S'.emb) ≫ F.val_fld_4550 := (Category.assoc _ _ _).symm

private theorem schemes_curves_prop_of_scheme_lem_740 {P : Scheme.{u}}
    (f : P ⟶ ⊥_ Scheme.{u}) : IsEmpty ↥P :=
  Function.isEmpty f.base

private theorem schemes_curves_eq_lem_2048 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (hT : T.IsSchemesCurvesLtPred8) (i : ℕ) :
    T.schemesCurvesDef_518 hT (i + 1) =
      coprod.desc (T.schemesCurvesDef_518 hT i) (T.schemesCurvesDef_642 i ≫ T.schemesCurvesDef_552 i) := by
  have hl : T.schemesCurvesDef_690 i ≫ T.schemesCurvesDef_518 hT (i + 1) = T.schemesCurvesDef_518 hT i := by
    refine T.schemes_curves_eq_of_scheme_lem_386 i ?_
    intro s hs
    calc T.absDef_292 s i hs ≫ T.schemesCurvesDef_690 i ≫ T.schemesCurvesDef_518 hT (i + 1)
        = (T.absDef_292 s i hs ≫ T.schemesCurvesDef_690 i) ≫ T.schemesCurvesDef_518 hT (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = T.absDef_292 s (i + 1) (Nat.lt_succ_of_lt hs) ≫ T.schemesCurvesDef_518 hT (i + 1) := by
          rw [T.schemes_curves_eq_lem_3384 s i hs]
      _ = T.schemesCurvesDef_642 s ≫ T.schemesCurvesDef_552 s :=
          T.schemes_curves_eq_lem_1882 hT s (i + 1) (Nat.lt_succ_of_lt hs)
      _ = T.absDef_292 s i hs ≫ T.schemesCurvesDef_518 hT i :=
          (T.schemes_curves_eq_lem_1882 hT s i hs).symm
  have hr : T.schemesCurvesDef_388 i ≫ T.schemesCurvesDef_518 hT (i + 1) = T.schemesCurvesDef_642 i ≫ T.schemesCurvesDef_552 i := by
    calc T.schemesCurvesDef_388 i ≫ T.schemesCurvesDef_518 hT (i + 1)
        = T.absDef_292 i (i + 1) (Nat.lt_succ_self i) ≫ T.schemesCurvesDef_518 hT (i + 1) := by
          rw [T.schemes_curves_eq_lem_3390 i]
      _ = T.schemesCurvesDef_642 i ≫ T.schemesCurvesDef_552 i :=
          T.schemes_curves_eq_lem_1882 hT i (i + 1) (Nat.lt_succ_self i)
  refine T.schemes_curves_eq_of_scheme_lem_1040 i ?_ ?_
  · exact hl.trans (coprod.inl_desc _ _).symm
  · exact hr.trans (coprod.inr_desc _ _).symm

private theorem scheme_ne_lem (F : SchemesCurvesNs406 S S')
    (h : S.IsSchemesCurvesLtPred8) :
    ∀ (i : ℕ), (∀ s, s < i → s < S.mvpolyPolySuppDef) →
      (∀ s, s < i → ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) →
      ∀ (P : Scheme.{u}) (q : P ⟶ S.schemeDef_40 i) (p : P ⟶ Y'),
        q ≫ S.schemesCurvesDef_518 h i = p ≫ F.artinGaloisDef_238 → IsEmpty ↥P := by
  intro i
  induction i with
  | zero =>
      intro _ _ P q _ _
      exact schemes_curves_prop_of_scheme_lem_740 q
  | succ n ih =>
      intro hlt h_ne_hyp_274 P q p hcomm
      have h1 : IsPullback (initial.to (S.schemeDef_40 n)) (initial.to Y')
          (S.schemesCurvesDef_518 h n) F.artinGaloisDef_238 :=
        schemes_curves_prop_of_scheme_lem_140 (S.schemesCurvesDef_518 h n) F.artinGaloisDef_238
          (fun Q a b hab =>
            ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
              (fun s hs => h_ne_hyp_274 s (Nat.lt_succ_of_lt hs)) Q a b hab)
      have h2 : IsPullback (initial.to (S.schemeDef_120 n)) (initial.to Y')
          (S.schemesCurvesDef_642 n ≫ S.schemesCurvesDef_552 n) F.artinGaloisDef_238 :=
        schemes_curves_prop_of_scheme_lem_140 (S.schemesCurvesDef_642 n ≫ S.schemesCurvesDef_552 n) F.artinGaloisDef_238
          (fun Q c d hcd =>
            F.schemes_curves_prop_of_scheme_lem_278 n (hlt n (Nat.lt_succ_self n))
              (h_ne_hyp_274 n (Nat.lt_succ_self n)) Q c d hcd)
      have h3 := schemes_curves_prop_of_scheme_lem_32 (initial.to (S.schemeDef_40 n))
        (initial.to (S.schemeDef_120 n)) (initial.to Y') (initial.to Y')
        (S.schemesCurvesDef_518 h n) (S.schemesCurvesDef_642 n ≫ S.schemesCurvesDef_552 n) F.artinGaloisDef_238 h1 h2
      have hcomm' : q ≫ coprod.desc (S.schemesCurvesDef_518 h n) (S.schemesCurvesDef_642 n ≫ S.schemesCurvesDef_552 n)
          = p ≫ F.artinGaloisDef_238 :=
        (congrArg (fun t : S.schemeDef_40 (n + 1) ⟶ Y => q ≫ t)
          (schemes_curves_eq_lem_2048 S h n)).symm.trans hcomm
      exact schemes_curves_prop_of_scheme_lem_740
        (h3.lift q p hcomm' ≫ coprod.desc (𝟙 (⊥_ Scheme.{u})) (𝟙 (⊥_ Scheme.{u})))

theorem schemes_curves_prop_of_scheme_lem_236 (F : SchemesCurvesNs406 S S') (h : S.IsSchemesCurvesLtPred8)
    (i : ℕ) (hlt : ∀ s, s < i → s < S.mvpolyPolySuppDef)
    (h_ne_hyp_274 : ∀ s, s < i → ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.schemeDef_40 i) (p : P ⟶ Y')
    (hcomm : q ≫ S.schemesCurvesDef_518 h i = p ≫ F.artinGaloisDef_238) : IsEmpty ↥P :=
  scheme_ne_lem F h i hlt h_ne_hyp_274 P q p hcomm

theorem schemes_curves_prop_of_scheme_lem_670 (F : SchemesCurvesNs406 S S') (h : S.IsSchemesCurvesLtPred8)
    {a b : ℕ} (hab : a ≤ b) (hlt : ∀ s, a ≤ s → s < b → s < S.mvpolyPolySuppDef)
    (h_ne_hyp_274 : ∀ s, a ≤ s → s < b → ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) {P : Scheme.{u}}
    (q : P ⟶ S.schemeDef_40 a) (p : P ⟶ Y')
    (hsq : IsPullback q p (S.schemesCurvesDef_518 h a) F.artinGaloisDef_238) :
    IsPullback (q ≫ S.schemesCurvesDef_466 hab) p (S.schemesCurvesDef_518 h b) F.artinGaloisDef_238 := by
  have main : ∀ (c : ℕ) (hac : a ≤ c),
      (∀ s, a ≤ s → s < c → s < S.mvpolyPolySuppDef) →
      (∀ s, a ≤ s → s < c → ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ s) →
      IsPullback (q ≫ S.schemesCurvesDef_466 hac) p (S.schemesCurvesDef_518 h c) F.artinGaloisDef_238 := by
    intro c hac
    induction c, hac using Nat.le_induction with
    | base =>
        intro _ _
        have ideal_mem_lem_130 : S.schemesCurvesDef_466 (Nat.le_refl a) = 𝟙 (S.schemeDef_40 a) := S.schemes_curves_eq_lem_3054 a
        have h_step_hyp_7996 : IsPullback (q ≫ S.schemesCurvesDef_466 (Nat.le_refl a)) p
            (S.schemesCurvesDef_518 h a) F.artinGaloisDef_238 := by
          rw [ideal_mem_lem_130, Category.comp_id]
          exact hsq
        exact h_step_hyp_7996
    | succ c hac ih =>
        intro h_lt_hyp_516 h_step_hyp_16232
        have ih' := ih (fun s h1 h2 => h_lt_hyp_516 s h1 (Nat.lt_succ_of_lt h2))
          (fun s h1 h2 => h_step_hyp_16232 s h1 (Nat.lt_succ_of_lt h2))
        have hc : c < S.mvpolyPolySuppDef := h_lt_hyp_516 c hac (Nat.lt_succ_self c)
        have hsk : ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ c := h_step_hyp_16232 c hac (Nat.lt_succ_self c)
        have hF : ∀ (Q : Scheme.{u}) (cc : Q ⟶ S.schemeDef_120 c) (d : Q ⟶ Y'),
            cc ≫ S.schemesCurvesDef_642 c ≫ S.schemesCurvesDef_552 c = d ≫ F.artinGaloisDef_238 → IsEmpty Q :=
          fun Q cc d hcomm => F.schemes_curves_prop_of_scheme_lem_278 c hc hsk Q cc d hcomm
        have hinl : S.schemesCurvesDef_690 c ≫ S.schemesCurvesDef_518 h (c + 1) = S.schemesCurvesDef_518 h c := by
          show S.schemesCurvesDef_690 c ≫ (coprod.inr : S.schemeDef_40 (c + 1) ⟶ S.schemeDef_206 (c + 1)) ≫
              (S.schemesCurvesDef_326 h).schemesCurvesDef_52 (c + 1) = S.schemesCurvesDef_518 h c
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, schemes_curves_eq_lem_2286]
          exact S.schemes_curves_eq_of_scheme_lem_1080 c ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 c)
        have hinr : S.schemesCurvesDef_388 c ≫ S.schemesCurvesDef_518 h (c + 1) =
            S.schemesCurvesDef_642 c ≫ S.schemesCurvesDef_552 c := by
          have h_eq_hyp_322 := S.schemes_curves_eq_lem_1882 h c (c + 1) (Nat.lt_succ_self c)
          rw [S.schemes_curves_eq_lem_3390 c] at h_eq_hyp_322
          exact h_eq_hyp_322
        have hdesc : (coprod.desc (S.schemesCurvesDef_518 h c) (S.schemesCurvesDef_642 c ≫ S.schemesCurvesDef_552 c) :
            S.schemeDef_40 c ⨿ S.schemeDef_120 c ⟶ Y) = S.schemesCurvesDef_518 h (c + 1) := by
          apply coprod.hom_ext
          · rw [coprod.inl_desc]
            exact hinl.symm
          · rw [coprod.inr_desc]
            exact hinr.symm
        have artin_galois_eq_lem_6348 : IsPullback ((q ≫ S.schemesCurvesDef_466 hac) ≫ S.schemesCurvesDef_690 c) p
            (S.schemesCurvesDef_518 h (c + 1)) F.artinGaloisDef_238 := by
          have deriv_eq_lem_426 := schemes_curves_prop_of_scheme_lem_546 (q ≫ S.schemesCurvesDef_466 hac) p
            (S.schemesCurvesDef_518 h c) F.artinGaloisDef_238 (S.schemesCurvesDef_642 c ≫ S.schemesCurvesDef_552 c) ih' hF
          rw [hdesc] at deriv_eq_lem_426
          exact deriv_eq_lem_426
        have mvpoly_poly_ideal_exists_lem_42 : S.schemesCurvesDef_466 (Nat.le_succ_of_le hac) = S.schemesCurvesDef_466 hac ≫ S.schemesCurvesDef_690 c :=
          S.schemes_curves_eq_lem_1972 hac
        have final : IsPullback (q ≫ S.schemesCurvesDef_466 (Nat.le_succ_of_le hac)) p
            (S.schemesCurvesDef_518 h (c + 1)) F.artinGaloisDef_238 := by
          rw [mvpoly_poly_ideal_exists_lem_42, ← Category.assoc]
          exact artin_galois_eq_lem_6348
        exact final
  exact main b hab hlt h_ne_hyp_274

theorem schemes_curves_prop_lem_1570 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    IsPullback (F.schemesCurvesDef_264 j hj) (S'.schemesCurvesDef_642 j ≫ S'.schemesCurvesDef_552 j)
      (S.schemesCurvesDef_642 (F.reindex j) ≫ S.schemesCurvesDef_552 (F.reindex j)) F.artinGaloisDef_238 :=
  (F.schemes_curves_prop_lem_944 j hj).paste_vert (F.schemes_curves_prop_lem_854 j hj.le)

def IsAbsLePred188 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ), j ≤ S'.mvpolyPolySuppDef → (S'.schemeDef_40 j ⟶ S.schemeDef_40 (F.reindex j))
  | 0, _ => eqToHom S'.scheme_eq_lem_336 ≫ initial.to (S.schemeDef_40 (F.reindex 0))
  | (j + 1), hj =>
      eqToHom (S'.schemes_curves_eq_lem_3876 j) ≫
        coprod.desc
          (IsAbsLePred188 F j (Nat.le_of_succ_le hj) ≫ S.schemesCurvesDef_466 (F.schemes_curves_le_lem_224 j hj))
          (F.schemesCurvesDef_264 j (by omega) ≫
            S.absDef_292 (F.reindex j) (F.reindex (j + 1)) (F.schemes_curves_lt_lem_38 j hj))

private theorem schemes_curves_eq_lem_58 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.mvpolyPolySuppDef) :
    F.IsAbsLePred188 (n + 1) hj =
      coprod.desc
        (F.IsAbsLePred188 n (Nat.le_of_succ_le hj) ≫ S.schemesCurvesDef_466 (F.schemes_curves_le_lem_224 n hj))
        (F.schemesCurvesDef_264 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
          S.absDef_292 (F.reindex n) (F.reindex (n + 1)) (F.schemes_curves_lt_lem_38 n hj)) := by
  have h0 : F.IsAbsLePred188 (n + 1) hj =
      eqToHom (S'.schemes_curves_eq_lem_3876 n) ≫
        coprod.desc
          (F.IsAbsLePred188 n (Nat.le_of_succ_le hj) ≫ S.schemesCurvesDef_466 (F.schemes_curves_le_lem_224 n hj))
          (F.schemesCurvesDef_264 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
            S.absDef_292 (F.reindex n) (F.reindex (n + 1)) (F.schemes_curves_lt_lem_38 n hj)) := rfl
  have coreArithmeticDef_2274 : eqToHom (S'.schemes_curves_eq_lem_3876 n) = 𝟙 (S'.schemeDef_40 (n + 1)) := eqToHom_refl _ _
  rw [h0, coreArithmeticDef_2274]
  exact Category.id_comp _

private theorem schemes_curves_eq_lem_2692 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_690 n ≫ F.IsAbsLePred188 (n + 1) hj =
      F.IsAbsLePred188 n (Nat.le_of_succ_le hj) ≫ S.schemesCurvesDef_466 (F.schemes_curves_le_lem_224 n hj) := by
  rw [schemes_curves_eq_lem_58 F n hj]
  exact coprod.inl_desc _ _

private theorem schemes_curves_eq_lem_3750 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (n : ℕ)
    (hj : n + 1 ≤ S'.mvpolyPolySuppDef) :
    S'.schemesCurvesDef_388 n ≫ F.IsAbsLePred188 (n + 1) hj =
      F.schemesCurvesDef_264 n (lt_of_lt_of_le (Nat.lt_succ_self n) hj) ≫
        S.absDef_292 (F.reindex n) (F.reindex (n + 1)) (F.schemes_curves_lt_lem_38 n hj) := by
  rw [schemes_curves_eq_lem_58 F n hj]
  exact coprod.inr_desc _ _

private theorem schemes_curves_le_lem_230 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] :
    ∀ (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) (s : ℕ) (hs : s < j),
      S'.absDef_292 s j hs ≫ F.IsAbsLePred188 j hj =
        F.schemesCurvesDef_264 s (lt_of_lt_of_le hs hj) ≫
          S.absDef_292 (F.reindex s) (F.reindex j) (F.schemes_curves_lt_lem_78 hs hj) := by
  intro j
  induction j with
  | zero =>
      intro hj s hs
      exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
      intro hj s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | heq
      · rw [S'.schemes_curves_eq_lem_3384 s n hlt, Category.assoc,
          schemes_curves_eq_lem_2692 F n hj, ← Category.assoc,
          ih (Nat.le_of_succ_le hj) s hlt, Category.assoc, S.schemes_curves_eq_lem_1310]
      · subst heq
        rw [S'.schemes_curves_eq_lem_3390 s, schemes_curves_eq_lem_3750 F s hj]

theorem schemes_curves_eq_lem_310 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef)
    (s : ℕ) (hs : s < j) :
    S'.absDef_292 s j hs ≫ F.IsAbsLePred188 j hj =
      F.schemesCurvesDef_264 s (lt_of_lt_of_le hs hj) ≫
        S.absDef_292 (F.reindex s) (F.reindex j) (F.schemes_curves_lt_lem_78 hs hj) :=
  schemes_curves_le_lem_230 F j hj s hs

private theorem schemes_curves_eq_lem_2680 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inl : T.schemeDef_40 c ⟶ T.schemeDef_40 c ⨿ T.schemeDef_120 c) ≫ T.schemesCurvesDef_466 hcb =
      T.schemesCurvesDef_466 (Nat.le_of_succ_le hcb) := by
  refine T.schemes_curves_eq_of_scheme_lem_386 c (fun s hs => ?_)
  have h1 := T.schemes_curves_eq_lem_3416 s c b hs hcb
  have h2 := T.schemes_curves_eq_lem_1310 hs (Nat.le_of_succ_le hcb)
  exact h1.trans h2.symm

private theorem schemes_curves_eq_lem_1764 (T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) {c b : ℕ}
    (hcb : c + 1 ≤ b) :
    (coprod.inr : T.schemeDef_120 c ⟶ T.schemeDef_40 c ⨿ T.schemeDef_120 c) ≫ T.schemesCurvesDef_466 hcb =
      T.absDef_292 c b hcb :=
  T.schemes_curves_eq_lem_356 c b hcb

private theorem schemes_curves_prop_of_scheme_lem_146 {P X Z W : Scheme.{u}} {f f' : P ⟶ X} {g : P ⟶ Z}
    {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hp : IsPullback f' g q u) : IsPullback f g q u := by
  subst hf
  exact hp

private theorem schemes_curves_prop_of_scheme_lem_264 {P X Z W : Scheme.{u}} {f f' : P ⟶ X}
    {g g' : P ⟶ Z} {q : X ⟶ W} {u : Z ⟶ W} (hf : f = f') (hg : g = g')
    (hp : IsPullback f' g' q u) : IsPullback f g q u := by
  subst hf
  subst hg
  exact hp

private theorem schemes_curves_prop_of_scheme_lem_74 {P X Z W : Scheme.{u}} {f : P ⟶ X} {g g' : P ⟶ Z}
    {q q' : X ⟶ W} {u : Z ⟶ W} (hg : g = g') (hq : q = q')
    (hp : IsPullback f g' q' u) : IsPullback f g q u := by
  subst hg
  subst hq
  exact hp

theorem schemes_curves_prop_lem_1664 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8) (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    IsPullback (F.IsAbsLePred188 j hj) (S'.schemesCurvesDef_518 h' j)
      (S.schemesCurvesDef_518 h (F.reindex j)) F.artinGaloisDef_238 := by
  have main : ∀ (m : ℕ) (hm : m ≤ S'.mvpolyPolySuppDef),
      IsPullback (F.IsAbsLePred188 m hm) (S'.schemesCurvesDef_518 h' m)
        (S.schemesCurvesDef_518 h (F.reindex m)) F.artinGaloisDef_238 := by
    intro m
    induction m with
    | zero =>
        intro hm
        have hI : IsInitial (S'.schemeDef_40 0) := initialIsInitial
        have hlen : F.reindex 0 ≤ S.mvpolyPolySuppDef := F.schemes_curves_le_lem_102 (Nat.zero_le S'.mvpolyPolySuppDef)
        have hempty : ∀ (P : Scheme.{u}) (a : P ⟶ S.schemeDef_40 (F.reindex 0)) (b : P ⟶ Y'),
            a ≫ S.schemesCurvesDef_518 h (F.reindex 0) = b ≫ F.artinGaloisDef_238 → IsEmpty ↥P := by
          intro P a b hcomm
          exact F.schemes_curves_prop_of_scheme_lem_236 h (F.reindex 0)
            (fun s hs => lt_of_lt_of_le hs hlen)
            (fun s hs j' hj' => F.schemes_curves_ne_lem_72 s hs j' hj') P a b hcomm
        have hpb :=
          schemes_curves_prop_of_scheme_lem_140 (S.schemesCurvesDef_518 h (F.reindex 0)) F.artinGaloisDef_238 hempty
        have e1 : F.IsAbsLePred188 0 hm = initial.to (S.schemeDef_40 (F.reindex 0)) :=
          hI.hom_ext _ _
        have e2 : S'.schemesCurvesDef_518 h' 0 = initial.to Y' := hI.hom_ext _ _
        exact schemes_curves_prop_of_scheme_lem_264 e1 e2 hpb
    | succ n ih =>
        intro hm
        have hn : n ≤ S'.mvpolyPolySuppDef := Nat.le_of_succ_le hm
        have hnlt : n < S'.mvpolyPolySuppDef := hm
        have hab : F.reindex n + 1 ≤ F.reindex (n + 1) := F.prop_fld_1446 n hnlt
        have hlen : F.reindex (n + 1) ≤ S.mvpolyPolySuppDef := F.schemes_curves_le_lem_102 hm
        have hcop := schemes_curves_prop_of_scheme_lem_32 (F.IsAbsLePred188 n hn)
          (F.schemesCurvesDef_264 n hnlt) (S'.schemesCurvesDef_518 h' n) (S'.schemesCurvesDef_642 n ≫ S'.schemesCurvesDef_552 n)
          (S.schemesCurvesDef_518 h (F.reindex n))
          (S.schemesCurvesDef_642 (F.reindex n) ≫ S.schemesCurvesDef_552 (F.reindex n)) F.artinGaloisDef_238 (ih hn)
          (F.schemes_curves_prop_lem_1570 n hnlt)
        have h_coprime_hyp_34 : IsPullback
            (coprod.map (F.IsAbsLePred188 n hn) (F.schemesCurvesDef_264 n hnlt))
            (S'.schemesCurvesDef_518 h' (n + 1)) (S.schemesCurvesDef_518 h (F.reindex n + 1)) F.artinGaloisDef_238 :=
          schemes_curves_prop_of_scheme_lem_74 (schemes_curves_eq_lem_2048 S' h' n)
            (schemes_curves_eq_lem_2048 S h (F.reindex n)) hcop
        have core_arithmetic_exists_lem_630 := F.schemes_curves_prop_of_scheme_lem_670 h hab
          (fun s _ det_eq_lem_132 => lt_of_lt_of_le det_eq_lem_132 hlen)
          (fun s hs1 det_eq_lem_132 j' hj' => F.schemes_curves_ne_lem_6 n hnlt s (by omega) det_eq_lem_132 j' hj')
          (coprod.map (F.IsAbsLePred188 n hn) (F.schemesCurvesDef_264 n hnlt))
          (S'.schemesCurvesDef_518 h' (n + 1)) h_coprime_hyp_34
        have hE : F.IsAbsLePred188 (n + 1) hm =
            coprod.map (F.IsAbsLePred188 n hn) (F.schemesCurvesDef_264 n hnlt) ≫
              S.schemesCurvesDef_466 hab := by
          refine S'.schemes_curves_eq_of_scheme_lem_1040 n ?_ ?_
          · exact (schemes_curves_eq_lem_2692 F n hm).trans
              ((coprod.inl_map_assoc (F.IsAbsLePred188 n hn)
                  (F.schemesCurvesDef_264 n hnlt) (S.schemesCurvesDef_466 hab)).trans
                (congrArg
                  (fun t : (S.schemeDef_40 (F.reindex n) ⟶ S.schemeDef_40 (F.reindex (n + 1))) =>
                    F.IsAbsLePred188 n hn ≫ t)
                  (schemes_curves_eq_lem_2680 S hab))).symm
          · exact (schemes_curves_eq_lem_3750 F n hm).trans
              ((coprod.inr_map_assoc (F.IsAbsLePred188 n hn)
                  (F.schemesCurvesDef_264 n hnlt) (S.schemesCurvesDef_466 hab)).trans
                (congrArg
                  (fun t : (S.schemeDef_120 (F.reindex n) ⟶ S.schemeDef_40 (F.reindex (n + 1))) =>
                    F.schemesCurvesDef_264 n hnlt ≫ t)
                  (schemes_curves_eq_lem_1764 S hab))).symm
        exact schemes_curves_prop_of_scheme_lem_146 hE core_arithmetic_exists_lem_630
  exact main j hj

def schemesCurvesDef_360 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    S'.schemeDef_206 j ⟶ S.schemeDef_206 (F.reindex j) :=
  coprod.map (F.schemesCurvesDef_54 j hj) (F.IsAbsLePred188 j hj)

theorem schemes_curves_eq_lem_3738 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    F.schemesCurvesDef_360 j hj = coprod.map (F.schemesCurvesDef_54 j hj) (F.IsAbsLePred188 j hj) := rfl

theorem schemes_curves_eq_lem_2432 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    (coprod.inl : S'.schemeDef_268 j ⟶ S'.schemeDef_206 j) ≫ F.schemesCurvesDef_360 j hj =
      F.schemesCurvesDef_54 j hj ≫
        (coprod.inl : S.schemeDef_268 (F.reindex j) ⟶ S.schemeDef_206 (F.reindex j)) := by
  simp [SchemesCurvesNs406.schemesCurvesDef_360]

theorem schemes_curves_eq_lem_1560 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef)
    (s : ℕ) (hs : s < j) :
    S'.absDef_292 s j hs ≫ (coprod.inr : S'.schemeDef_40 j ⟶ S'.schemeDef_206 j) ≫
        F.schemesCurvesDef_360 j hj =
      F.schemesCurvesDef_264 s (lt_of_lt_of_le hs hj) ≫
        S.absDef_292 (F.reindex s) (F.reindex j) (F.schemes_curves_lt_lem_78 hs hj) ≫
          (coprod.inr : S.schemeDef_40 (F.reindex j) ⟶ S.schemeDef_206 (F.reindex j)) := by
  rw [F.schemes_curves_eq_lem_3738 j hj, coprod.inr_map, ← Category.assoc,
    F.schemes_curves_eq_lem_310 j hj s hs, Category.assoc]

theorem schemes_curves_prop_lem_1388 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8)
    (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) : AlgebraicGeometry.Flat (F.schemesCurvesDef_360 j hj) := by
  have hsq := schemes_curves_prop_of_scheme_lem_32 (F.schemesCurvesDef_54 j hj) (F.IsAbsLePred188 j hj)
    (S'.schemesCurvesDef_552 j) (S'.schemesCurvesDef_518 h' j) (S.schemesCurvesDef_552 (F.reindex j))
    (S.schemesCurvesDef_518 h (F.reindex j)) F.artinGaloisDef_238 (F.schemes_curves_prop_lem_854 j hj)
    (F.schemes_curves_prop_lem_1664 h h' j hj)
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat F.artinGaloisDef_238 := F.schemes_curves_eq_lem_3660
  rw [F.schemes_curves_eq_lem_3738 j hj]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip matrix_linear_exists_of_mvpoly_poly_lem_80

theorem schemes_curves_prop_lem_686 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8)
    (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    IsPullback (F.schemesCurvesDef_360 j hj) ((S'.schemesCurvesDef_326 h').schemesCurvesDef_52 j)
      ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 (F.reindex j)) F.artinGaloisDef_238 := by
  have key := schemes_curves_prop_of_scheme_lem_32 (F.schemesCurvesDef_54 j hj)
    (F.IsAbsLePred188 j hj) (S'.schemesCurvesDef_552 j) (S'.schemesCurvesDef_518 h' j)
    (S.schemesCurvesDef_552 (F.reindex j)) (S.schemesCurvesDef_518 h (F.reindex j)) F.artinGaloisDef_238
    (F.schemes_curves_prop_lem_854 j hj) (F.schemes_curves_prop_lem_1664 h h' j hj)
  rw [S'.schemes_curves_eq_lem_2544 h' j, S.schemes_curves_eq_lem_2544 h (F.reindex j)] at key
  rw [F.schemes_curves_eq_lem_3738 j hj]
  exact key

end SchemesCurvesNs406

end SchemesCurvesNs936

end
