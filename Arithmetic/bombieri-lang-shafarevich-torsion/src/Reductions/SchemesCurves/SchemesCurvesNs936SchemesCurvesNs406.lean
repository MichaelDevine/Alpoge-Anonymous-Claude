import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart81
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_hyp_28916 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_28916]

structure SchemesCurvesNs406 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916) where
  val_fld_4550 : S'.schemeDef_56 ⟶ S.schemeDef_56
  val_fld_3992 : AlgebraicGeometry.Flat val_fld_4550
  artinGaloisDef_238 : Y' ⟶ Y
  val_fld_6294 : IsPullback artinGaloisDef_238 S'.emb S.emb val_fld_4550
  reindex : ℕ → ℕ
  matrixDef_676 : ∀ j : ℕ, j ≤ S'.mvpolyPolySuppDef → (S'.artinGaloisDef_40 j ⟶ S.artinGaloisDef_40 (reindex j))
  prop_fld_86 : ∀ j : ℕ, j < S'.mvpolyPolySuppDef → reindex j < S.mvpolyPolySuppDef
  prop_fld_1446 : ∀ j : ℕ, j < S'.mvpolyPolySuppDef → reindex j < reindex (j + 1)
  prop_fld_204 : reindex S'.mvpolyPolySuppDef = S.mvpolyPolySuppDef
  prop_fld_244 : ∀ (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef),
    IsPullback (matrixDef_676 j hj) (S'.schemesCurvesDef_470.schemesCurvesDef_52 j)
      (S.schemesCurvesDef_470.schemesCurvesDef_52 (reindex j)) val_fld_4550
  prop_fld_2120 : ∀ (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.mvpolyPolySuppDef → reindex j' ≠ m) →
    IsPullback (matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi) (S'.schemesCurvesDef_470.schemesCurvesDef_52 j)
      (S.schemesCurvesDef_470.schemesCurvesDef_52 i) val_fld_4550
  schemes_curves_prop_lem_522 : ∀ (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (matrixDef_676 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hσ)
      (S'.idealDef_10 j) (S.idealDef_10 (reindex j)) (matrixDef_676 j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.mvpolyPolySuppDef),
    S'.idealDef_184 j = (S.idealDef_184 (reindex j)).comap (matrixDef_676 j (Nat.le_of_lt hj))
  prop_fld_894 : ∀ i, i < S.mvpolyPolySuppDef → (∀ j, j < S'.mvpolyPolySuppDef → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.artinGaloisDef_40 i) (p : P ⟶ S'.schemeDef_56),
      IsPullback q p (S.schemesCurvesDef_470.schemesCurvesDef_52 i) val_fld_4550 → (S.idealDef_184 i).comap q = ⊤

namespace SchemesCurvesNs406

variable {S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} {S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916}

instance h_step_hyp_13124 (F : SchemesCurvesNs406 S S') :
    AlgebraicGeometry.Flat F.val_fld_4550 := F.val_fld_3992

private theorem schemes_curves_le_lem_204
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem schemes_curves_lt_lem_34 (F : SchemesCurvesNs406 S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.mvpolyPolySuppDef) :
    F.reindex i < F.reindex j :=
  schemes_curves_le_lem_204 (σ := F.reindex) (N := S'.mvpolyPolySuppDef)
    F.prop_fld_1446 j hj i hij

theorem schemes_curves_le_lem_102 (F : SchemesCurvesNs406 S S') {j : ℕ} (hj : j ≤ S'.mvpolyPolySuppDef) :
    F.reindex j ≤ S.mvpolyPolySuppDef := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.prop_fld_204
  · exact le_of_lt (F.prop_fld_86 j h)

theorem schemes_curves_prop_lem_1268 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.Flat (F.matrixDef_676 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.prop_fld_244 j hj).flip F.val_fld_3992

theorem schemes_curves_prop_lem_1212 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.Smooth F.val_fld_4550]
    (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.Smooth (F.matrixDef_676 j hj) := by
  have hsq : IsPullback (F.matrixDef_676 j hj) (S'.schemesCurvesDef_470.schemesCurvesDef_52 j)
      (S.schemesCurvesDef_470.schemesCurvesDef_52 (F.reindex j)) F.val_fld_4550 := F.prop_fld_244 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem schemes_curves_ne_lem_72 (F : SchemesCurvesNs406 S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.schemes_curves_lt_lem_34 h0 (le_of_lt hj))
  omega

theorem schemes_curves_ne_lem_6 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.mvpolyPolySuppDef) :
    F.reindex j' ≠ m := by
  intro h_zmod_eq_hyp_14
  rcases Nat.lt_or_ge j' (j + 1) with hlt | IsSumExistsPred28
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.schemes_curves_lt_lem_34 h (le_of_lt hj))
      · have h_step_hyp_38906 : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst h_step_hyp_38906
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le IsSumExistsPred28 with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.schemes_curves_lt_lem_34 h (le_of_lt hj'))
    omega

private theorem schemes_curves_ne_lem_50 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.mvpolyPolySuppDef → F.reindex j' ≠ m) →
      (S.idealDef_222 i).comap (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi)
        = (S.idealDef_222 (F.reindex j)).comap (F.matrixDef_676 j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have h_eq_hyp_2712 : i = F.reindex j := by omega
      subst h_eq_hyp_2712
      rw [S.schemesCurvesDef_470.schemes_curves_eq_lem_2952 hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum h_ne_hyp_274
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.mvpolyPolySuppDef := F.schemes_curves_le_lem_102 hj
      have hiS : i + 1 ≤ S.mvpolyPolySuppDef := le_trans hi1 hlen
      have := S.schemes_curves_prop_lem_1424 (i + 1) hiS
      have h_mem_hyp_962 := ih (i + 1) hi1 (by omega)
        (fun m hm matrix_linear_eq_zero_lem_508 j' hj' => h_ne_hyp_274 m (by omega) matrix_linear_eq_zero_lem_508 j' hj')
      have h_step_hyp_8128 : S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi1 ≫ S.idealDef_10 i = S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi := by
        have h := S.schemesCurvesDef_470.schemes_curves_eq_lem_2442 (Nat.le_succ i) hi1
        rw [← S.schemesCurvesDef_470.schemes_curves_eq_lem_2434] at h
        exact h
      have htop : (S.idealDef_184 i).comap (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi) = ⊤ :=
        F.prop_fld_894 i (by omega) (fun j' hj' => h_ne_hyp_274 i le_rfl (by omega) j' hj')
          (S'.artinGaloisDef_40 j) (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi)
          (S'.schemesCurvesDef_470.schemesCurvesDef_52 j) (F.prop_fld_2120 j hj i hi h_ne_hyp_274)
      have hg : ((S.idealDef_184 i).comap (S.idealDef_10 i)).comap
          (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, h_step_hyp_8128]
        exact htop
      have hst := schemes_curves_eq_of_ideal_scheme_lem_792 (S.idealDef_10 i)
        (S.idealDef_184 i) (S.idealDef_222 i) (F.matrixDef_676 j hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hi1) hg
      rw [← h_mem_hyp_962, S.schemes_curves_eq_lem_2360 i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        h_step_hyp_8128]

theorem schemes_curves_eq_lem_640 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    S'.idealDef_222 j = (S.idealDef_222 (F.reindex j)).comap (F.matrixDef_676 j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have h_ne_hyp_274 : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.mvpolyPolySuppDef → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.schemes_curves_ne_lem_72 m hm j' hj'
      have h_eq_hyp_322 := schemes_curves_ne_lem_50 F 0 hj (F.reindex 0) 0 h0 (by omega) h_ne_hyp_274
      have h_step_hyp_24042 : IsPullback (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0)
          (S'.schemesCurvesDef_470.schemesCurvesDef_52 0) (S.schemesCurvesDef_470.schemesCurvesDef_52 0) F.val_fld_4550 :=
        F.prop_fld_2120 0 hj 0 h0 h_ne_hyp_274
      have hcomm : S'.schemesCurvesDef_470.isoZero.inv ≫ (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0)
          = F.val_fld_4550 ≫ S.schemesCurvesDef_470.isoZero.inv := by
        have h1 := h_step_hyp_24042.w
        rw [S.schemesCurvesDef_470.schemes_curves_eq_lem_120, S'.schemesCurvesDef_470.schemes_curves_eq_lem_120] at h1
        have h2 : (S'.schemesCurvesDef_470.isoZero.inv ≫ (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0)) ≫
            S.schemesCurvesDef_470.isoZero.hom
            = (F.val_fld_4550 ≫ S.schemesCurvesDef_470.isoZero.inv) ≫ S.schemesCurvesDef_470.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.schemesCurvesDef_470.isoZero.hom).mp h2
      have hD : IsPullback F.val_fld_4550 S'.schemesCurvesDef_470.isoZero.inv S.schemesCurvesDef_470.isoZero.inv
          (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.artinGaloisDef_238 (S'.emb ≫ S'.schemesCurvesDef_470.isoZero.inv)
          (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0) :=
        F.val_fld_6294.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.schemesCurvesDef_470.isoZero.inv) :=
        schemes_curves_prop_of_scheme_lem_746 hC
      have : AlgebraicGeometry.Flat (F.matrixDef_676 0 hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) h_step_hyp_24042.flip inferInstance
      rw [← h_eq_hyp_322, S'.scheme_eq_lem_268, S.scheme_eq_lem_268]
      exact schemes_curves_eq_of_scheme_lem_1090 hC
  | succ n ih =>
      intro hj
      have hn : n < S'.mvpolyPolySuppDef := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.mvpolyPolySuppDef := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.prop_fld_1446 n hn
      have hlen : F.reindex (n + 1) ≤ S.mvpolyPolySuppDef := F.schemes_curves_le_lem_102 hj
      have h_mem_hyp_962 := ih hnle
      have h_exists_hyp_110 : S'.idealDef_184 n
          = (S.idealDef_184 (F.reindex n)).comap (F.matrixDef_676 n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.matrixDef_676 n hnle) := F.schemes_curves_prop_lem_1268 n hnle
      have := S.schemes_curves_prop_lem_1424 (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.schemes_curves_prop_lem_1424 (n + 1) hj
      have hst := schemes_curves_eq_of_ideal_scheme_lem_794
        (S.idealDef_10 (F.reindex n)) (F.matrixDef_676 n hnle) (S'.idealDef_10 n)
        (F.matrixDef_676 (n + 1) hj ≫ S.schemesCurvesDef_470.ideal_prime_eq_zero_lem hσ)
        (F.schemes_curves_prop_lem_522 n hn hσ) (S.idealDef_184 (F.reindex n))
        (S.idealDef_222 (F.reindex n))
        (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 (F.reindex n) (F.prop_fld_86 n hn))
      have h_le_hyp_14362 : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.mvpolyPolySuppDef → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.schemes_curves_ne_lem_6 n hn m (by omega) h2 j' hj'
      have h_eq_hyp_322 := schemes_curves_ne_lem_50 F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) h_le_hyp_14362
      rw [← h_eq_hyp_322, S.schemes_curves_eq_lem_2360 (F.reindex n), hst, ← h_mem_hyp_962, ← h_exists_hyp_110]
      exact S'.schemes_curves_eq_lem_2360 n

private theorem schemes_curves_eq_of_scheme_lem_1082
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem scheme_eq_of_closed_lem_22
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have det_exists_lem_30 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq det_exists_lem_30.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq det_exists_lem_30
  exact schemes_curves_eq_of_scheme_lem_1082 g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem schemes_curves_eq_of_ideal_scheme_lem_808
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (matrix_eq_zero_lem_168 : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst matrix_eq_zero_lem_168
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := scheme_eq_of_closed_lem_22 (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem schemes_curves_eq_lem_3306 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    ∃ g : S'.schemeDef_268 j ⟶ S.schemeDef_268 (F.reindex j),
      g ≫ S.IsSchemesCurvesLePred14 (F.reindex j) = S'.IsSchemesCurvesLePred14 j ≫ F.matrixDef_676 j hj ∧
        IsPullback g (S'.IsSchemesCurvesLePred14 j) (S.IsSchemesCurvesLePred14 (F.reindex j)) (F.matrixDef_676 j hj) := by
  have matrix_eq_zero_lem_168 : S'.idealDef_222 j
      = Scheme.Hom.ker (pullback.fst (F.matrixDef_676 j hj)
          (S.idealDef_222 (F.reindex j)).subschemeι) := F.schemes_curves_eq_lem_640 j hj
  exact schemes_curves_eq_of_ideal_scheme_lem_808 (F.matrixDef_676 j hj)
    (S.idealDef_222 (F.reindex j)) (S'.idealDef_222 j) matrix_eq_zero_lem_168

def schemesCurvesDef_54 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    S'.schemeDef_268 j ⟶ S.schemeDef_268 (F.reindex j) :=
  (F.schemes_curves_eq_lem_3306 j hj).choose

theorem schemes_curves_eq_lem_1564 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    F.schemesCurvesDef_54 j hj ≫ S.IsSchemesCurvesLePred14 (F.reindex j) = S'.IsSchemesCurvesLePred14 j ≫ F.matrixDef_676 j hj :=
  (F.schemes_curves_eq_lem_3306 j hj).choose_spec.1

theorem schemes_curves_prop_lem_1170 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    IsPullback (F.schemesCurvesDef_54 j hj) (S'.IsSchemesCurvesLePred14 j) (S.IsSchemesCurvesLePred14 (F.reindex j))
      (F.matrixDef_676 j hj) :=
  (F.schemes_curves_eq_lem_3306 j hj).choose_spec.2

theorem schemes_curves_prop_lem_1552 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.Flat (F.schemesCurvesDef_54 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.schemes_curves_prop_lem_1170 j hj).flip (F.schemes_curves_prop_lem_1268 j hj)

theorem schemes_curves_prop_lem_838 (F : SchemesCurvesNs406 S S') [AlgebraicGeometry.Smooth F.val_fld_4550]
    (j : ℕ) (hj : j ≤ S'.mvpolyPolySuppDef) :
    AlgebraicGeometry.Smooth (F.schemesCurvesDef_54 j hj) := by
  have : AlgebraicGeometry.Smooth (F.matrixDef_676 j hj) := F.schemes_curves_prop_lem_1212 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.schemes_curves_prop_lem_1170 j hj).flip inferInstance

end SchemesCurvesNs406

def schemesCurvesDef_164 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916)
    (f : S'.schemeDef_56 ⟶ S.schemeDef_56) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : SchemesCurvesNs566 f S'.schemesCurvesDef_470 S.schemesCurvesDef_470) :
    SchemesCurvesNs406 S S' where
  val_fld_4550 := f
  val_fld_3992 := inferInstance
  artinGaloisDef_238 := b
  val_fld_6294 := hb
  reindex := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose
  matrixDef_676 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose
  prop_fld_86 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.1
  prop_fld_1446 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.1
  prop_fld_204 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.1
  prop_fld_244 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.2.1
  prop_fld_2120 := (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.2.2.1
  schemes_curves_prop_lem_522 :=
    (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  prop_fld_894 :=
    (SchemesCurvesNs566.schemes_curves_exists_of_scheme_lem_10 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end SchemesCurvesNs936

end
