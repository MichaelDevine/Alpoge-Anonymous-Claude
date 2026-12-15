import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart77
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart87
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs144
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936Abs292
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs406

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_hyp_28916 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_28916]
  {S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} {S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916}

private theorem schemes_curves_eq_of_scheme_lem_188 {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem schemes_curves_eq_lem_324 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.matrixDef_676 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hσ =
      S'.idealDef_10 j ≫ F.matrixDef_676 j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.prop_fld_1446 j hj
  have key : S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hσ' ≫ S.idealDef_10 (F.reindex j) = S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hσ := by
    rw [show S.idealDef_10 (F.reindex j) = S.schemesCurvesDef_470.ideal_prime_eq_zero_lem (Nat.le_succ (F.reindex j)) from
        S.schemesCurvesDef_470.schemes_curves_eq_lem_2434 _, S.schemesCurvesDef_470.schemes_curves_eq_lem_2442]
  have hw := (F.schemes_curves_prop_lem_522 j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem schemes_curves_eq_lem_3056 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.schemesCurvesDef_54 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_328 hσ =
      S'.schemesCurvesDef_570 j ≫ F.schemesCurvesDef_54 j (le_of_lt hj) := by
  have : Mono (S.IsSchemesCurvesLePred14 (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.IsSchemesCurvesLePred14 (F.reindex j))]
  have e1 : (F.schemesCurvesDef_54 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_328 hσ) ≫
        S.IsSchemesCurvesLePred14 (F.reindex j)
      = S'.IsSchemesCurvesLePred14 (j + 1) ≫ (S'.idealDef_10 j ≫ F.matrixDef_676 j (le_of_lt hj)) := by
    rw [Category.assoc, S.schemes_curves_eq_lem_3924, ← Category.assoc, F.schemes_curves_eq_lem_1564,
      Category.assoc, F.schemes_curves_eq_lem_324 j hj hσ]
  have e2 : (S'.schemesCurvesDef_570 j ≫ F.schemesCurvesDef_54 j (le_of_lt hj)) ≫ S.IsSchemesCurvesLePred14 (F.reindex j)
      = S'.IsSchemesCurvesLePred14 (j + 1) ≫ (S'.idealDef_10 j ≫ F.matrixDef_676 j (le_of_lt hj)) := by
    rw [Category.assoc, F.schemes_curves_eq_lem_1564, ← Category.assoc, S'.schemes_curves_eq_lem_3074, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem schemes_curves_eq_lem_3164 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    (coprod.inr : S'.schemeDef_40 j ⟶ S'.schemeDef_206 j) ≫ F.schemesCurvesDef_360 j hj =
      F.IsAbsLePred188 j hj ≫
        (coprod.inr : S.schemeDef_40 (F.reindex j) ⟶ S.schemeDef_206 (F.reindex j)) := by
  simp [SchemesCurvesNs406.schemesCurvesDef_360]

private theorem schemes_curves_eq_lem_1796 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.mvpolyPolySuppDef)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.schemesCurvesDef_22 j ≫ F.schemesCurvesDef_360 j (le_of_lt hj) =
      F.schemesCurvesDef_360 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_64 hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.schemeDef_268 (j + 1) ⟶ S'.schemeDef_206 (j + 1)) ≫
          (S'.schemesCurvesDef_22 j ≫ F.schemesCurvesDef_360 j (le_of_lt hj))
        = S'.schemesCurvesDef_570 j ≫ F.schemesCurvesDef_54 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.schemes_curves_eq_lem_2948, Category.assoc, F.schemes_curves_eq_lem_2432]
    have e2 : (coprod.inl : S'.schemeDef_268 (j + 1) ⟶ S'.schemeDef_206 (j + 1)) ≫
          (F.schemesCurvesDef_360 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_64 hσ)
        = S'.schemesCurvesDef_570 j ≫ F.schemesCurvesDef_54 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.schemes_curves_eq_lem_2432, Category.assoc, S.schemes_curves_eq_lem_766,
        ← Category.assoc, F.schemes_curves_eq_lem_3056 j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.schemes_curves_eq_of_scheme_lem_386 (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.schemes_curves_eq_lem_1560 (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.schemes_curves_eq_lem_1560 j (le_of_lt hj) s hlt
      have h2 := S.schemes_curves_eq_lem_1310 (F.schemes_curves_lt_lem_78 hlt (le_of_lt hj)) hσ
      have h3 := S.schemes_curves_eq_lem_1964 hσ
      have core_arithmetic_eq_lem_23628 := S'.schemes_curves_eq_of_scheme_lem_1080 j (F.schemesCurvesDef_360 j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.schemes_curves_eq_lem_3384 s j hlt]
      simp only [Category.assoc]
      rw [core_arithmetic_eq_lem_23628, h4, h3]
    · subst heq
      have h1 := F.schemes_curves_eq_lem_1560 (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.schemes_curves_eq_lem_3552 hσ (le_refl (F.reindex s))
          (F.prop_fld_1446 s hj), S.schemes_curves_eq_lem_3252]
      rw [S'.schemes_curves_eq_lem_3390 s]
      simp only [Category.id_comp]
      rw [S'.schemes_curves_eq_of_scheme_lem_52 s (F.schemesCurvesDef_360 s (le_of_lt hj)),
        F.schemes_curves_eq_lem_2432, F.schemes_curves_eq_of_scheme_lem_1000 s hj coprod.inl]

private theorem schemes_curves_eq_lem_3904 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.mvpolyPolySuppDef) :
    S'.idealSchemeDef_50 i = (S.idealSchemeDef_50 (F.reindex i)).comap (F.schemesCurvesDef_360 i hi.le) := by
  apply SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_492
  · have l1 : (S'.idealSchemeDef_50 i).comap
        (coprod.inl : S'.schemeDef_268 i ⟶ S'.schemeDef_206 i) = S'.idealSchemeDef_58 i := by
      rw [S'.scheme_eq_lem_206, SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_694,
        Scheme.IdealSheafData.ker_subschemeι]
    have sqrtNormIntegralDef : (S.idealSchemeDef_50 (F.reindex i)).comap
        (coprod.inl : S.schemeDef_268 (F.reindex i) ⟶ S.schemeDef_206 (F.reindex i))
        = S.idealSchemeDef_58 (F.reindex i) := by
      rw [S.scheme_eq_lem_206, SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_694,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.schemes_curves_eq_lem_2432,
      Scheme.IdealSheafData.comap_comp, sqrtNormIntegralDef, ← F.schemes_curves_eq_lem_1708 i hi]
  · have r1 : (S'.idealSchemeDef_50 i).comap
        (coprod.inr : S'.schemeDef_40 i ⟶ S'.schemeDef_206 i) = ⊤ := by
      rw [S'.scheme_eq_lem_206]
      exact SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_236 _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.schemes_curves_eq_lem_3164,
      Scheme.IdealSheafData.comap_comp, S.scheme_eq_lem_206,
      SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_236]
    simp

private theorem schemes_curves_eq_lem_1524 (F : SchemesCurvesNs406 S S') (h : S.IsSchemesCurvesLtPred8) (i : ℕ)
    (hi : i < S.mvpolyPolySuppDef) (h_ne_hyp_274 : ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ i) :
    ((S.schemesCurvesDef_326 h).center i).comap (pullback.snd F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 i)) = ⊤ := by
  rw [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_1286]
  apply SchemesCurvesNs936.schemes_curves_eq_of_ideal_supp_lem_40
  intro x hx
  rw [S.scheme_eq_lem_206] at hx
  have hmem : (pullback.snd F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 i)) x ∈
      closure (Set.range
        (⇑((S.idealSchemeDef_58 i).subschemeι ≫
          (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.idealSchemeDef_58 i).subschemeι ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)))
      ⊆ (⇑(coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) ''
        (↑(S.idealSchemeDef_58 i).support : Set (S.schemeDef_268 i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.idealSchemeDef_58 i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)
  have h_closed_hyp_30 : IsClosed (↑(S.idealSchemeDef_58 i).support : Set (S.schemeDef_268 i)) :=
    (S.idealSchemeDef_58 i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) ''
      (↑(S.idealSchemeDef_58 i).support : Set (S.schemeDef_268 i))) :=
    hce.isClosedMap _ h_closed_hyp_30
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have matrix_linear_eq_lem_2406 : (S.IsSchemesCurvesLePred14 i) a ∈ (↑(S.idealDef_184 i).support : Set (S.artinGaloisDef_40 i)) :=
    S.supp_subset_lem_38 i ha
  set b := (pullback.fst F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 i)) x with hb
  have h_diff_on_diff_eventually_hyp := schemes_curves_eq_of_scheme_lem_188 (pullback.condition (f := F.artinGaloisDef_238)
    (g := (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_diff_on_diff_eventually_hyp
  have h_eq_hyp_5870 : ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 i) ((coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) a)
      = (S.schemesCurvesDef_552 i) a :=
    schemes_curves_eq_of_scheme_lem_188 (SchemesCurvesNs936.schemes_curves_eq_lem_900 S h i) a
  have h_eq_hyp_2418 := schemes_curves_eq_of_scheme_lem_188 F.val_fld_6294.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_eq_hyp_2418
  have hae := schemes_curves_eq_of_scheme_lem_188 (S.schemes_curves_eq_lem_1346 i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have h_eq_hyp_1154 : F.val_fld_4550 (S'.emb b) = (S.schemesCurvesDef_470.schemesCurvesDef_52 i) ((S.IsSchemesCurvesLePred14 i) a) := by
    rw [← h_eq_hyp_2418, ← hae, ← h_eq_hyp_5870, hax, ← h_diff_on_diff_eventually_hyp]
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.IsSchemesCurvesLePred14 i) a) h_eq_hyp_1154
  have hcs := F.prop_fld_894 i hi (fun j hj => h_ne_hyp_274 j hj)
    (pullback F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i))
    (pullback.snd F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i))
    (pullback.fst F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i))
    ((IsPullback.of_hasPullback F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i)).flip)
  have h_step_hyp_21172 : (pullback.snd F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i)) z ∈
      (S.idealDef_184 i).support := by
    rw [hz2]; exact matrix_linear_eq_lem_2406
  have hz : z ∈ ((S.idealDef_184 i).comap
      (pullback.snd F.val_fld_4550 (S.schemesCurvesDef_470.schemesCurvesDef_52 i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h_step_hyp_21172
  rw [hcs] at hz
  simp at hz
  exact hz

private def schemesCurvesDef_594 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8)
    (i : ℕ) (hi : i ≤ (S'.schemesCurvesDef_326 h').length) :
    (S'.schemesCurvesDef_326 h').IsAbsEqPred4 i ≅ pullback F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 (F.reindex i)) :=
  ((F.schemes_curves_prop_lem_686 h h' i
    (by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi)).flip).isoPullback

private theorem schemes_curves_eq_lem_1956 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8)
    (i : ℕ) (hi : i ≤ (S'.schemesCurvesDef_326 h').length) :
    (F.schemesCurvesDef_594 h h' i hi).hom ≫ pullback.fst F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 (F.reindex i))
      = (S'.schemesCurvesDef_326 h').schemesCurvesDef_52 i :=
  IsPullback.isoPullback_hom_fst _

private theorem schemes_curves_eq_lem_2380 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8)
    (i : ℕ) (hi : i ≤ (S'.schemesCurvesDef_326 h').length) :
    (F.schemesCurvesDef_594 h h' i hi).hom ≫ pullback.snd F.artinGaloisDef_238 ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 (F.reindex i))
      = F.schemesCurvesDef_360 i (by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem schemes_curves_prop_lem_642 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8) :
    SchemesCurvesNs144 F.artinGaloisDef_238 (S'.schemesCurvesDef_326 h') (S.schemesCurvesDef_326 h) := by
  refine ⟨F.reindex, fun i hi => F.schemesCurvesDef_594 h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi ⊢
    exact F.prop_fld_86 i hi
  · intro i j hj hij
    rw [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hj
    exact F.schemes_curves_lt_lem_34 hij hj
  · rw [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852, SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852]
    exact F.prop_fld_204
  · intro i hi hns
    have hi' : i < S.mvpolyPolySuppDef := by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi
    have h_ne_hyp_274 : ∀ j, j < S'.mvpolyPolySuppDef → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852], he⟩
    rintro ⟨x, hx⟩
    rw [F.schemes_curves_eq_lem_1524 h i hi' h_ne_hyp_274] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.schemes_curves_eq_lem_1956 h h' i hi
  · intro i hi hr
    have hi' : i < S'.mvpolyPolySuppDef := by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.schemes_curves_eq_lem_1956, Category.assoc,
        SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_292, F.schemes_curves_eq_lem_1956,
        SchemesCurvesNs174.schemes_curves_eq_lem_2434, SchemesCurvesNs174.schemes_curves_eq_lem_1100]
    · rw [Category.assoc, F.schemes_curves_eq_lem_2380, Category.assoc,
        SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_984, ← Category.assoc, F.schemes_curves_eq_lem_2380,
        SchemesCurvesNs936.schemes_curves_eq_lem_2286, SchemesCurvesNs936.schemes_curves_eq_lem_2676]
      exact F.schemes_curves_eq_lem_1796 i hi' hr
  · intro i hi
    have hi' : i < S'.mvpolyPolySuppDef := by rwa [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_2852] at hi
    rw [F.schemes_curves_eq_lem_2380, SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_1286, SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_1286]
    exact F.schemes_curves_eq_lem_3904 i hi'

theorem schemes_curves_prop_lem_300 (F : SchemesCurvesNs406 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.IsSchemesCurvesLtPred8) (h' : S'.IsSchemesCurvesLtPred8) :
    SchemesCurvesNs566 F.artinGaloisDef_238 (S'.schemesCurvesDef_126 h') (S.schemesCurvesDef_126 h) :=
  (F.schemes_curves_prop_lem_642 h h').schemes_curves_prop_of_scheme_lem_422

end SchemesCurvesNs406

end SchemesCurvesNs936

end
