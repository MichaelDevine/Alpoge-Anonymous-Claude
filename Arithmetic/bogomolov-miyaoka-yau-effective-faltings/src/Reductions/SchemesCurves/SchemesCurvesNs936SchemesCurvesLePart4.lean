import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart51
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart14
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

def IsSchemesCurvesLePred16 (P : ℕ → Prop) : Prop :=
  ∀ (R : SchemesCurvesNs932.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.CoreArithmeticModelNs → P R.dim →
    (∀ x : ↥R.scheme, idealIdealDef_62 R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.schemesCurvesDef_52, R.IsSchemesCurvesPropPred64 hft) →
      (R.injDef L f).CoreArithmeticModelNs ∧
      P (R.injDef L f).dim ∧
      (∀ x : ↥(R.injDef L f).scheme,
        idealIdealDef_62 (R.injDef L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.injDef L f).schemesCurvesDef_52,
        (R.injDef L f).IsSchemesCurvesPropPred64 hft)

theorem SchemesCurvesNs932.schemes_curves_eq_lem_458 (S : SchemesCurvesNs932.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.injDef L f).boundary.length = S.boundary.length := by
  have h : (S.injDef L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.schemes_curves_eq_lem_1090 L f)
  rw [h]
  simp

namespace SchemesCurvesNs814

private theorem ideal_lt_lem_16 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.schemes_curves_eq_lem_14 s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem schemes_curves_nonempty_of_scheme_lem_10 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (SchemesCurvesNs506 g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.IsAbsEqPred4 (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.IsAbsEqPred4 (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_624
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : SchemesCurvesDataNs p I m E) (t : SchemesCurvesDataNs p' I' m' E')
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesDataNs.schemes_curves_eq_lem_2562] at h

private def idealSchemeDef_18
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : SchemesCurvesDataNs p I m E) (t : SchemesCurvesDataNs p' I' m' E')
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.schemes_curves_le_of_ideal_scheme_lem_50 hi)

private theorem schemes_curves_prop_of_ideal_scheme_lem_370
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : SchemesCurvesDataNs p I m E) (t : SchemesCurvesDataNs p' I' m' E')
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h0 : 0 ≤ t.length) :
    idealSchemeDef_18 s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem schemes_curves_eq_of_ideal_scheme_lem_550 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (SchemesCurvesNs346.idealAbsDef_30 s H b).comap (eqToHom hh) = SchemesCurvesNs346.idealAbsDef_30 s H a := by
  subst hab
  simp

private theorem schemes_curves_prop_of_ideal_scheme_lem_504
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g)
    (s : SchemesCurvesDataNs p I m E) (t : SchemesCurvesDataNs p' I' m' E')
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      SchemesCurvesNs346.idealAbsDef_30 t (H.comap g) i
        = (SchemesCurvesNs346.idealAbsDef_30 s H i).comap (idealSchemeDef_18 s t D i hi) := by
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  have hlen := schemes_curves_eq_of_ideal_scheme_lem_624 s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_490, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_490,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      schemes_curves_prop_of_ideal_scheme_lem_370 s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := h_supp_mem_hyp_60 (i + 1) (by omega)
    have := h_step_hyp_47464 (i + 1) (by omega)
    have h_step_hyp_27966 : AlgebraicGeometry.Flat (idealSchemeDef_18 s t D i hle) :=
      D.schemes_curves_prop_lem_264 i (t.schemes_curves_le_of_ideal_scheme_lem_50 hle)
    have := h_step_hyp_27966
    have hsq : IsPullback (idealSchemeDef_18 s t D (i + 1) hi) (t.map i) (s.map i)
        (idealSchemeDef_18 s t D i hle) := by
      have h := D.pullback i (t.schemes_curves_lt_of_ideal_scheme_lem_12 hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (idealSchemeDef_18 s t D (i + 1) hi) a b (idealSchemeDef_18 s t D i hle) →
          IsPullback (idealSchemeDef_18 s t D (i + 1) hi) (t.map i) (s.map i) (idealSchemeDef_18 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (SchemesCurvesDataNs.schemes_curves_eq_lem_2978 t i)
        (SchemesCurvesDataNs.schemes_curves_eq_lem_2978 s i) h
    have hc : t.center i = (s.center i).comap (idealSchemeDef_18 s t D i hle) := by
      have h := D.center_eq i (t.schemes_curves_lt_of_ideal_scheme_lem_12 hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (idealSchemeDef_18 s t D i hle) →
          t.center i = (s.center i).comap (idealSchemeDef_18 s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (SchemesCurvesDataNs.schemes_curves_eq_lem_2120 t i)
        (SchemesCurvesDataNs.schemes_curves_eq_lem_2120 s i) h
    have key := schemes_curves_eq_of_ideal_scheme_lem_794 (s.map i)
      (idealSchemeDef_18 s t D i hle) (t.map i) (idealSchemeDef_18 s t D (i + 1) hi) hsq (s.center i)
      (SchemesCurvesNs346.idealAbsDef_30 s H i) (s.prop_fld_1030 i (by omega))
    rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_266, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_266, key, ih hle, hc]

private theorem schemes_curves_prop_of_ideal_scheme_lem_530
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g)
    (s : SchemesCurvesDataNs p I m E) (t : SchemesCurvesDataNs p' I' m' E')
    (D : SchemesCurvesNs506 g t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = idealSchemeDef_18 s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (schemes_curves_eq_of_ideal_scheme_lem_624 s t D))) :
    SchemesCurvesNs346.idealIdealDef_58 t (H.comap g)
      = (SchemesCurvesNs346.idealIdealDef_58 s H).comap top := by
  have h1 := schemes_curves_prop_of_ideal_scheme_lem_504 matrix_linear_exists_of_mvpoly_poly_lem_80 s t D h_supp_mem_hyp_60 h_step_hyp_47464 H t.length le_rfl
  rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, htop,
    Scheme.IdealSheafData.comap_comp,
    schemes_curves_eq_of_ideal_scheme_lem_550 s H t.length s.length (schemes_curves_eq_of_ideal_scheme_lem_624 s t D)
      (congrArg s.obj (schemes_curves_eq_of_ideal_scheme_lem_624 s t D))]
  exact h1

private theorem schemes_curves_prop_of_deriv_lem_18
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T T' : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (h_step_hyp_58448 : P T'.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))]
    (hV' : (S.injDef L f).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(S.injDef L f).scheme,
      idealIdealDef_62 (S.injDef L f).ideal x ≤ ((S.injDef L f).mult : ℕ∞))
    (h_step_hyp_55880 : (S.injDef L f).dim ≤ T'.dim)
    (hbc : IsSchemesCurvesLePred16.{u} P)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : SchemesCurvesDataNs (S.injDef L f).schemesCurvesDef_52 (S.injDef L f).ideal
      (S.injDef L f).mult (S.injDef L f).boundary)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52))
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (h_step_hyp_39690 : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12)
    (keep j : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs)
    (h_step_hyp_4602 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (SchemesCurvesNs182.idealIdealDef_64 S L f s t D extra) keep).CoreArithmeticModelNs)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (SchemesCurvesNs182.idealIdealDef_64 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ CoreArithmeticNs1746 ∈ (s.boundary s.length).take keep,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (CoreArithmeticNs1746.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_hyp_61926 : ∀ CoreArithmeticNs1746 ∈ (t.boundary t.length).take keep,
      IsIdealAbsIdealIffPred2 (t.ideal t.length) (S.injDef L f).mult ∩
        (CoreArithmeticNs1746.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      (SchemesCurvesNs346.idealDef_188 hinv T' (fun S' _ i => A i S') (S.injDef L f) t extra'
        keep j).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S s extra keep
        j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  subst h_step_hyp_39690
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 hV s h_finite_hyp_148 extra keep h_step_hyp_34806
  have h_le_hyp_4380 := h_eq_hyp_2502.schemes_curves_le_of_ideal_lem_74 hV' t h_finite_hyp_58 (SchemesCurvesNs182.idealIdealDef_64 S L f s t D extra) keep h_step_hyp_55880
  have hP := hmono _ _ hdim h_step_hyp_50318
  have hP2 := hmono _ _ h_le_hyp_4380 h_step_hyp_58448
  have h_step_hyp_40500 : ∀ x : ↥(SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).ideal x
        ≤ ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).mult : ℕ∞) :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mp
      (SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc)
  have h_step_hyp_27208 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52,
      (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).IsSchemesCurvesPropPred64 hft :=
    fun _ => SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc
  obtain ⟨h_step_hyp_15584, hPb, h_step_hyp_55252, h_step_hyp_52604⟩ :=
    hbc (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep) L f hVc hP h_step_hyp_40500 h_step_hyp_27208
  exact SchemesCurvesNs182.schemes_curves_prop_of_deriv_lem_16 S L f s t D hderiv h_eq_hyp_2502 hinv P A B j
    (hspec j) T T' extra keep h_finite_hyp_148 h_finite_hyp_58 hV hm hO
    (SchemesCurvesNs384.schemes_curves_le_lem_408 h_eq_hyp_2502 S hV s) hV' h_eq_hyp_4800
    (SchemesCurvesNs384.schemes_curves_le_lem_408 h_eq_hyp_2502 (S.injDef L f) hV' t) hdim hP hVc hj hsep
    h_le_hyp_4380 hP2 h_step_hyp_4602 hj' h_step_hyp_61926 h_step_hyp_15584 hPb h_step_hyp_55252 h_step_hyp_52604

private theorem schemes_curves_prop_of_deriv_lem_8
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T T' : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (h_step_hyp_58448 : P T'.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))]
    (hV' : (S.injDef L f).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(S.injDef L f).scheme,
      idealIdealDef_62 (S.injDef L f).ideal x ≤ ((S.injDef L f).mult : ℕ∞))
    (h_step_hyp_55880 : (S.injDef L f).dim ≤ T'.dim)
    (hbc : IsSchemesCurvesLePred16.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
        (SchemesCurvesNs346.idealAbsDef_2 hinv T' (fun S' _ i => A i S')
          (S.injDef L f) j).schemesCurvesDef_138.toSchemesCurvesNs174
        (SchemesCurvesNs346.idealAbsDef_2 hinv T (fun S' _ i => A i S') S
          j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_340, SchemesCurvesNs504.schemes_curves_eq_lem_340]
    exact schemes_curves_nonempty_of_scheme_lem_10 _ _ _
      (schemes_curves_eq_zero_of_ideal_scheme_lem_8 _ _ _ _) (schemes_curves_eq_zero_of_ideal_scheme_lem_8 _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_2236, SchemesCurvesNs504.schemes_curves_eq_lem_2236]
    have h_finite_hyp_148 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV
      (SchemesCurvesNs346.idealAbsDef_2 hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have h_finite_hyp_58 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 (S.injDef L f) hV'
      (SchemesCurvesNs346.idealAbsDef_2 hinv T' (fun S' _ i => A i S') (S.injDef L f) j) _ le_rfl
    exact schemes_curves_prop_of_deriv_lem_18 hderiv h_eq_hyp_2502 hinv P hmono A B hspec T T' h_step_hyp_50318 h_step_hyp_58448 S
      hV hO h_step_hyp_34806 L f hV' h_eq_hyp_4800 h_step_hyp_55880 hbc _ _ h_finite_hyp_148 h_finite_hyp_58 D [] [] rfl 0 j
      (SchemesCurvesNs384.ideal_prop_lem_78 h_eq_hyp_2502 S hV _ h_finite_hyp_148)
      (SchemesCurvesNs384.ideal_prop_lem_78 h_eq_hyp_2502 (S.injDef L f) hV' _ h_finite_hyp_58)
      (ideal_lt_lem_16 S _ j (by omega))
      (ideal_lt_lem_16 (S.injDef L f) _ j
        (by rw [SchemesCurvesNs932.schemes_curves_eq_lem_458]; omega))
      (SchemesCurvesNs384.supp_mem_lem_14 S _) (SchemesCurvesNs384.supp_mem_lem_14 (S.injDef L f) _)

private theorem schemes_curves_prop_of_deriv_lem
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T T' : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (h_step_hyp_58448 : P T'.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))]
    (hV' : (S.injDef L f).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(S.injDef L f).scheme,
      idealIdealDef_62 (S.injDef L f).ideal x ≤ ((S.injDef L f).mult : ℕ∞))
    (h_step_hyp_55880 : (S.injDef L f).dim ≤ T'.dim)
    (hbc : IsSchemesCurvesLePred16.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (h_lt_hyp_1960 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.injDef L f).schemesCurvesDef_52],
      SchemesCurvesNs646 (S.injDef L f).base (S.injDef L f).schemesCurvesDef_52
        (S.injDef L f).ideal (S.injDef L f).mult
        (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))))
    (h_step_hyp_61448 : SchemesCurvesNs108 (S.injDef L f).schemesCurvesDef_52
      [H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))])
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : SchemesCurvesDataNs (S.injDef L f).schemesCurvesDef_52 (S.injDef L f).ideal
      (S.injDef L f).mult (S.injDef L f).boundary)
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hsep : ∀ CoreArithmeticNs1746 ∈ (s.boundary s.length).take S.boundary.length,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (CoreArithmeticNs1746.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_hyp_61926 : ∀ CoreArithmeticNs1746 ∈ (t.boundary t.length).take S.boundary.length,
      IsIdealAbsIdealIffPred2 (t.ideal t.length) (S.injDef L f).mult ∩
        (CoreArithmeticNs1746.support : Set ↥(t.obj t.length)) = ∅) :
    SchemesCurvesNs138 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      (SchemesCurvesNs346.idealDef_188 hinv T' (fun S' _ i => A i S') (S.injDef L f) t
        [SchemesCurvesNs346.idealIdealDef_58 t
          (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)))]
        S.boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S s
        [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length 0).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have := hV.val_fld_6262
  have := hV'.val_fld_6262
  have hlen : (S.injDef L f).boundary.length = S.boundary.length :=
    SchemesCurvesNs932.schemes_curves_eq_lem_458 S L f
  have h_finite_hyp_148 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 S hV s _ le_rfl
  have h_finite_hyp_58 := SchemesCurvesNs246.schemes_curves_finite_lem_52 h_eq_hyp_2502 (S.injDef L f) hV' t _
    le_rfl
  have h_supp_mem_hyp_60 := SchemesCurvesNs384.schemes_curves_le_lem_408 h_eq_hyp_2502 S hV s
  have h_step_hyp_47464 := SchemesCurvesNs384.schemes_curves_le_lem_408 h_eq_hyp_2502 (S.injDef L f) hV' t
  have htop : SchemesCurvesNs182.schemesCurvesDef_74 S L f s t D
      = idealSchemeDef_18 s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (schemes_curves_eq_of_ideal_scheme_lem_624 s t D)) :=
    D.schemes_curves_eq_of_scheme_lem_1116
  have hE : (SchemesCurvesNs346.idealIdealDef_58 s H).comap (SchemesCurvesNs182.schemesCurvesDef_74 S L f s t D)
      = SchemesCurvesNs346.idealIdealDef_58 t
        (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))) :=
    (schemes_curves_prop_of_ideal_scheme_lem_530
      ‹AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))›
      s t D h_supp_mem_hyp_60 h_step_hyp_47464 H (SchemesCurvesNs182.schemesCurvesDef_74 S L f s t D) htop).symm
  have h_step_hyp_29728 : SchemesCurvesNs182.idealIdealDef_64 S L f s t D [SchemesCurvesNs346.idealIdealDef_58 s H]
      = [SchemesCurvesNs346.idealIdealDef_58 t
          (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)))] := by
    show [(SchemesCurvesNs346.idealIdealDef_58 s H).comap (SchemesCurvesNs182.schemesCurvesDef_74 S L f s t D)] = _
    rw [hE]
  have h_step_hyp_47386 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52)
      ([SchemesCurvesNs346.idealIdealDef_58 s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104]
    exact schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 S hV hO H hH s
      (SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_168 S s H h_step_hyp_41032) s.length le_rfl
  have h_step_hyp_35484 : SchemesCurvesNs108 (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52)
      (SchemesCurvesNs182.idealIdealDef_64 S L f s t D [SchemesCurvesNs346.idealIdealDef_58 s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [h_step_hyp_29728, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104, ← hlen]
    exact schemes_curves_prop_of_ideal_lem_108 h_eq_hyp_2502 (S.injDef L f) hV' h_eq_hyp_4800
      (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))) h_lt_hyp_1960 t
      (SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_168 (S.injDef L f) t
        (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))) h_step_hyp_61448) t.length le_rfl
  have h_eq_hyp_5584 := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 S hV s h_finite_hyp_148
    [SchemesCurvesNs346.idealIdealDef_58 s H] S.boundary.length h_step_hyp_47386
  have h_eq_hyp_820 := SchemesCurvesNs246.schemes_curves_prop_of_ideal_lem_18 h_eq_hyp_2502 (S.injDef L f) hV' t h_finite_hyp_58
    (SchemesCurvesNs182.idealIdealDef_64 S L f s t D [SchemesCurvesNs346.idealIdealDef_58 s H]) S.boundary.length h_step_hyp_35484
  obtain ⟨D2⟩ := schemes_curves_prop_of_deriv_lem_18 hderiv h_eq_hyp_2502 hinv P hmono A B hspec T T' h_step_hyp_50318
    h_step_hyp_58448 S hV hO h_step_hyp_34806 L f hV' h_eq_hyp_4800 h_step_hyp_55880 hbc s t h_finite_hyp_148 h_finite_hyp_58 D [SchemesCurvesNs346.idealIdealDef_58 s H]
    [SchemesCurvesNs346.idealIdealDef_58 t
      (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)))]
    h_step_hyp_29728.symm S.boundary.length 0 h_eq_hyp_5584 h_eq_hyp_820 (by simp) (by simp [SchemesCurvesNs182.idealIdealDef_64]) hsep h_step_hyp_61926
  exact D2.schemes_curves_eq_lem_1760

theorem schemes_curves_prop_of_deriv_lem_14
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T T' : SchemesCurvesNs932.{u}) (h_step_hyp_50318 : P T.dim) (h_step_hyp_58448 : P T'.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_hyp_34806 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))]
    (hV' : (S.injDef L f).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(S.injDef L f).scheme,
      idealIdealDef_62 (S.injDef L f).ideal x ≤ ((S.injDef L f).mult : ℕ∞))
    (h_le_hyp_68 : (S.injDef L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (h_lt_hyp_1960 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.injDef L f).schemesCurvesDef_52],
      SchemesCurvesNs646 (S.injDef L f).base (S.injDef L f).schemesCurvesDef_52
        (S.injDef L f).ideal (S.injDef L f).mult
        (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))))
    (h_step_hyp_61448 : SchemesCurvesNs108 (S.injDef L f).schemesCurvesDef_52
      [H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))])
    (hbc : IsSchemesCurvesLePred16.{u} P) :
    SchemesCurvesNs138 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      (SchemesCurvesNs346.idealDef_50 hinv T' (fun S' _ i => A i S') (S.injDef L f)
        (H.comap (pullback.fst S.schemesCurvesDef_52
          (schemesCurvesDef_646 S.base L f)))).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T (fun S' _ i => A i S') S H).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have hlen : (S.injDef L f).boundary.length = S.boundary.length :=
    SchemesCurvesNs932.schemes_curves_eq_lem_458 S L f
  obtain ⟨D⟩ := schemes_curves_prop_of_deriv_lem_8 hderiv h_eq_hyp_2502 hinv P hmono A B hspec T T'
    h_step_hyp_50318 h_step_hyp_58448 S hV hO h_step_hyp_34806 L f hV' h_eq_hyp_4800 h_le_hyp_68 hbc S.boundary.length le_rfl
  have h_eq_hyp_7836 := SchemesCurvesNs384.schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T h_step_hyp_50318
    S hV hO h_step_hyp_34806 H h_step_hyp_41032 S.boundary.length le_rfl
  have h_eq_hyp_82 := SchemesCurvesNs384.schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T'
    h_step_hyp_58448 (S.injDef L f) hV' h_eq_hyp_4800 h_le_hyp_68
    (H.comap (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))) h_step_hyp_61448
    (S.injDef L f).boundary.length le_rfl
  rw [hlen] at h_eq_hyp_82
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112, SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112, hlen]
  exact schemes_curves_prop_of_deriv_lem hderiv h_eq_hyp_2502 hinv P hmono A B hspec T T' h_step_hyp_50318 h_step_hyp_58448 S hV
    hO h_step_hyp_34806 L f hV' h_eq_hyp_4800 h_le_hyp_68 hbc H hH h_step_hyp_41032 h_lt_hyp_1960 h_step_hyp_61448
    (SchemesCurvesNs346.idealAbsDef_2 hinv T (fun S' _ i => A i S') S S.boundary.length)
    (SchemesCurvesNs346.idealAbsDef_2 hinv T' (fun S' _ i => A i S') (S.injDef L f)
      S.boundary.length)
    D (SchemesCurvesNs384.supp_mem_lem_22 S _ S.boundary.length h_eq_hyp_7836.1)
    (SchemesCurvesNs384.supp_mem_lem_22 (S.injDef L f) _ S.boundary.length h_eq_hyp_82.1)

end SchemesCurvesNs814

end SchemesCurvesNs936

end
