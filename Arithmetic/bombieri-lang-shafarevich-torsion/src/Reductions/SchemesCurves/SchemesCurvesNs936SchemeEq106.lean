import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem scheme_eq_lem_106 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 q U n) :
    (morphismRestrict g U ≫ c.map) ≫ schemesCurvesDef_378 k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem schemes_curves_prop_of_scheme_lem_864 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : SchemesCurvesNs632 q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.val_fld_5402
  infer_instance

def SchemesCurvesNs632.schemeDef_228 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : SchemesCurvesNs632 q U n) :
    SchemesCurvesNs632 (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  val_fld_5964 := scheme_eq_lem_106 g c
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_864 g c

@[simp] theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_368 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : SchemesCurvesNs632 q U n) :
    (SchemesCurvesNs632.schemeDef_228 g c).map = morphismRestrict g U ≫ c.map := rfl

def IsIdealAbsSchemeLePred {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem schemes_curves_eq_of_ideal_scheme_lem_1056 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    IsIdealAbsSchemeLePred f I = idealSchemeIdealDef_14 f I :=
  le_antisymm (sSup_le fun _ matrix_eq_zero_lem_168 => Scheme.IdealSheafData.le_map_iff_comap_le.mpr matrix_eq_zero_lem_168)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem schemes_curves_prop_lem_1658 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176 =
      ⨅ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
        IsIdealAbsSchemeLePred (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i) := by
  have h : ∀ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      idealSchemeIdealDef_14 ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).ι i)
          ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i) =
        IsIdealAbsSchemeLePred (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)
          ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i) :=
    fun _ => (schemes_curves_eq_of_ideal_scheme_lem_1056 _ _).symm
  show (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idealDef_22 = _
  unfold SchemesCurvesNs346.SchemesCurvesNs352.idealDef_22
  exact iInf_congr h

theorem schemes_curves_le_lem_316 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176 ≤
      IsIdealAbsSchemeLePred (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i) := by
  refine le_trans (le_of_eq (schemes_curves_prop_lem_1658 T core_arithmetic_eq_lem_15176)) ?_
  exact iInf_le (fun j : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx =>
    IsIdealAbsSchemeLePred (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 j) ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef j)) i

theorem schemes_curves_le_lem_388 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) ≤
      (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((schemes_curves_le_lem_316 T core_arithmetic_eq_lem_15176 i).trans_eq (schemes_curves_eq_of_ideal_scheme_lem_1056 _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem schemes_curves_subset_of_scheme_lem_14 {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem schemes_curves_eq_of_ideal_scheme_lem_796 {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem schemes_curves_eq_lem_1358 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (hres : ∀ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
        (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i)
    (i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx) :
    @idealSchemeIdealDef_4 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme
        (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176) (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) =
      ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i).comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv :=
  (SchemesCurvesNs680.schemes_curves_eq_of_ideal_lem_102 T core_arithmetic_eq_lem_15176 i (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)).trans
    (congrArg (fun J : (SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 i).IdealSheafData =>
      J.comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv) (hres i))

theorem schemes_curves_prop_lem_1280 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    [AlgebraicGeometry.LocallyOfFiniteType (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52]
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (hres : ∀ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
        (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i) :
    SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal
      (SchemesCurvesNs504.schemesCurvesDef_746 T) (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176) := by
  have := core_arithmetic_eq_lem_15176.charZero
  have := core_arithmetic_eq_lem_15176.smooth
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  have h_finite_hyp_158 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52)
  intro x
  obtain ⟨i, hxi⟩ := SchemesCurvesNs680.schemes_curves_mem_lem_34 T core_arithmetic_eq_lem_15176 x
  have h_step_hyp_57670 : AlgebraicGeometry.IsAffine (SchemesCurvesNs680.schemeDef_260 T core_arithmetic_eq_lem_15176 i) := h_step_hyp_58940.prop_fld_2292 i
  have h_step_hyp_37276 : IsAffineOpen (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) :=
    isAffineOpen_opensRange (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)
  refine ⟨SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i, h_step_hyp_37276, hxi, ?_⟩
  have h_step_hyp_37300 : SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i ≫ SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 =
      ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι :=
    scheme_eq_lem_96 T.scheme (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i
  have hsub : ∀ y : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme,
      y ∈ (↑(SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) :
        Set ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme) →
      (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176).base y ∈
        (↑((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176).base ((SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i).base z) =
        ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι.base z := by
      rw [← h_step_hyp_37300]
      rfl
    rw [hz]
    exact schemes_curves_subset_of_scheme_lem_14 _ ⟨z, rfl⟩
  rcases h_step_hyp_58940.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, matrix_eq_lem_588⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have h_eq_hyp_7082 : y ∈ IsIdealAbsIdealIffPred2
          ((SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176))
          (SchemesCurvesNs504.schemesCurvesDef_746 T) := hy
      rw [schemes_curves_eq_of_ideal_scheme_lem_246 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176)
        (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T)] at h_eq_hyp_7082
      have h_norm_le_hyp_32 : (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176).base y ∈
          IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T) := h_eq_hyp_7082
      exact (Set.disjoint_left.mp hdisj) h_norm_le_hyp_32 (hsub y hy2)
    · rw [schemes_curves_eq_lem_1358 T core_arithmetic_eq_lem_15176 hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, SchemesCurvesNs680.schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c, j, ?_, ?_⟩
    · rw [schemes_curves_eq_lem_1358 T core_arithmetic_eq_lem_15176 hres i, hloc]
      exact (SchemesCurvesNs680.schemes_curves_eq_lem_1596 T core_arithmetic_eq_lem_15176 i c {j}).symm
    · have h_step_hyp_48596 : c.mvpolyPolyIdealDef_54 {j} ≤
          (idealIdealDef_2 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
            (SchemesCurvesNs504.schemesCurvesDef_746 T)).comap
            ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι := matrix_eq_lem_588
      have hmax : idealIdealDef_2 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base
            (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
            (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_746 T) =
          (idealIdealDef_2 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
            (SchemesCurvesNs504.schemesCurvesDef_746 T)).comap (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) :=
        schemes_curves_eq_of_ideal_scheme_lem_64 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176)
          (SchemesCurvesNs504.schemesCurvesDef_746 T - 1) (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
      have h1 : (SchemesCurvesNs680.schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c).mvpolyPolyIdealDef_54 {j}
          = (c.mvpolyPolyIdealDef_54 {j}).comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv :=
        SchemesCurvesNs680.schemes_curves_eq_lem_1596 T core_arithmetic_eq_lem_15176 i c {j}
      have h2 := schemes_curves_eq_of_ideal_scheme_lem_796 (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i).ι
        (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176)
        (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι
        (SchemesCurvesNs680.schemes_curves_eq_lem_3512 T core_arithmetic_eq_lem_15176 i)
        (idealIdealDef_2 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
          (SchemesCurvesNs504.schemesCurvesDef_746 T))
      have h3 : (c.mvpolyPolyIdealDef_54 {j}).comap (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv ≤
          ((idealIdealDef_2 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176)
            (SchemesCurvesNs504.schemesCurvesDef_746 T)).comap
              ((SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).val_fld_1310 i).ι).comap
            (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv :=
        Scheme.IdealSheafData.comap_mono _ h_step_hyp_48596
      show (SchemesCurvesNs680.schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c).mvpolyPolyIdealDef_54 {j} ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).base
          (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
          (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).ideal (SchemesCurvesNs504.schemesCurvesDef_746 T))
          (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem schemes_curves_prop_lem_456 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (hres : ∀ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
        (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i)
    (x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).scheme) :
    SchemesCurvesNs908 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176] x := by
  obtain ⟨i, hxi⟩ := SchemesCurvesNs680.schemes_curves_mem_lem_34 T core_arithmetic_eq_lem_15176 x
  have h1 := SchemesCurvesNs680.schemes_curves_eq_of_ideal_lem_102 T core_arithmetic_eq_lem_15176 i (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)
  rcases h_step_hyp_58940.dichotomy i with ⟨h_step_hyp_1664, htop⟩ | ⟨n, c, j, hlocal, h_step_hyp_15070⟩
  · have h2 : ((SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)).comap
        (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 := by
      have := SchemesCurvesNs504.schemes_curves_prop_lem_552 T core_arithmetic_eq_lem_15176
      have := core_arithmetic_eq_lem_15176.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (SchemesCurvesNs504.schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      schemes_curves_exists_of_scheme_lem_24 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 x
        (SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i) hxi
    have h_step_hyp_1378 : idealSchemeIdealDef_4 (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176) U = ⊤ := by
      apply schemes_curves_eq_of_ideal_scheme_lem_806 <;> assumption
    refine schemes_curves_prop_of_ideal_scheme_lem_246 ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t log_height_finrank_eq_zero_of_mvpoly_poly_lem _hst
      simp at log_height_finrank_eq_zero_of_mvpoly_poly_lem
    · intro r hr h_step_hyp_37296
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact h_step_hyp_1378
    · intro r _hr t log_height_finrank_eq_zero_of_mvpoly_poly_lem
      simp at log_height_finrank_eq_zero_of_mvpoly_poly_lem
  · have h2 : ((SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i)).comap
        (SchemesCurvesNs680.schemesCurvesDef_88 T core_arithmetic_eq_lem_15176 i).inv = (SchemesCurvesNs680.schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c).mvpolyPolyIdealDef_54 {j} := by
      rw [hres i, hlocal, SchemesCurvesNs680.schemes_curves_eq_lem_1596]
    have key := h1.trans h2
    refine schemes_curves_prop_of_ideal_scheme_lem_246
      ⟨SchemesCurvesNs680.schemesCurvesDef_104 T core_arithmetic_eq_lem_15176 i, hxi, n, SchemesCurvesNs680.schemesCurvesDef_572 T core_arithmetic_eq_lem_15176 i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t h_step_hyp_9840 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t log_height_finrank_eq_zero_of_mvpoly_poly_lem
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj log_height_finrank_eq_zero_of_mvpoly_poly_lem
      exact key

theorem schemes_curves_prop_lem_562 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 T))
    (hres : ∀ i : (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).idx,
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs680.schemesCurvesDef_348 T core_arithmetic_eq_lem_15176 i) =
        (SchemesCurvesNs504.schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).polyIdealDef i)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSchemePropPred2 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      (SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176)) :
    SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176] := by
  refine (schemes_curves_prop_of_ideal_scheme_lem_582 _ _).mpr
    ⟨?_, fun x => schemes_curves_prop_lem_456 T core_arithmetic_eq_lem_15176 h_step_hyp_58940 hres x⟩
  intro D hD
  have hD' : D = SchemesCurvesNs504.idealDef_108 T core_arithmetic_eq_lem_15176 := List.mem_singleton.mp hD
  subst hD'
  exact polynomial_rings_eq_of_mvpoly_poly_lem_560

end SchemesCurvesNs936

end
