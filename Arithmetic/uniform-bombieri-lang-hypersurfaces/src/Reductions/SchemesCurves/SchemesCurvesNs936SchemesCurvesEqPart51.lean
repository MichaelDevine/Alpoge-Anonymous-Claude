import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_626 {X Y : Scheme.{u}} (q : X ⟶ Y) (CoreArithmeticNs428 : List Y.IdealSheafData) :
    (CoreArithmeticNs428.map (fun A => A.comap q)).prod = CoreArithmeticNs428.prod.comap q := by
  induction CoreArithmeticNs428 with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih]

private theorem schemes_curves_eq_of_ideal_scheme_lem_468 {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem schemes_curves_eq_of_scheme_lem_1160 {X Y Z : Scheme.{u}} (b : SchemesCurvesNs174 X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.IsAbsEqPred4 i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.schemesCurvesDef_52 i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.IsAbsEqPred4 n) h)) v (b.schemesCurvesDef_52 j) g := by
  subst h
  simpa using hp

private theorem schemes_curves_eq_of_ideal_scheme_lem_448 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (artinGaloisDef_162 ComplexAnalyticNs18 : List X.IdealSheafData) (SchemesCurvesNs856 coreArithmeticDef_2398 : List Y.IdealSheafData) (keep : ℕ)
    (hE : SchemesCurvesNs856 = artinGaloisDef_162.map (fun A => A.comap g)) (hB : coreArithmeticDef_2398 = ComplexAnalyticNs18.map (fun A => A.comap g)) :
    SchemesCurvesNs856 ++ coreArithmeticDef_2398.drop keep = (artinGaloisDef_162 ++ ComplexAnalyticNs18.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem schemes_curves_eq_of_ideal_scheme_lem_148 {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemesCurvesNs932.mk k X q I m E = SchemesCurvesNs932.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem schemes_curves_prop_of_scheme_lem_532 {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (hd : SchemesCurvesNs138 g t s) :
    SchemesCurvesNs138 g' t s := by
  subst h
  exact hd

private theorem schemes_curves_prop_lem_324 {T T' : SchemesCurvesNs932.{u}} (h : T = T') (core_arithmetic_eq_lem_15176 : T'.CoreArithmeticModelNs) :
    T.CoreArithmeticModelNs := by
  subst h
  exact core_arithmetic_eq_lem_15176

private theorem schemes_curves_prop_lem_1088 (P : ℕ → Prop) {T T' : SchemesCurvesNs932.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem schemes_curves_prop_lem_1194 {T T' : SchemesCurvesNs932.{u}} (h : T = T')
    (ho : T'.IsSchemesCurvesIffPred20) : T.IsSchemesCurvesIffPred20 := by
  subst h
  exact ho

private theorem schemes_curves_lt_lem_58 {T T' : SchemesCurvesNs932.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem schemes_curves_prop_lem_480 {T T' : SchemesCurvesNs932.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52)
    (h_finite_hyp_152 : AlgebraicGeometry.LocallyOfFiniteType T'.schemesCurvesDef_52)
    (hd : T'.IsSchemesCurvesPropPred64 h_finite_hyp_152) : T.IsSchemesCurvesPropPred64 hft := by
  subst h
  exact hd

private theorem schemes_curves_prop_of_scheme_lem_676 (A : SchemesCurvesNs54.{u})
    {T T' : SchemesCurvesNs932.{u}} (h : T = T')
    {X : Scheme.{u}} {B : SchemesCurvesNs174 X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : SchemesCurvesNs138 φ (A T).toSchemesCurvesNs174 B) :
    SchemesCurvesNs138 φ' (A T').toSchemesCurvesNs174 B := by
  subst h
  cases hφ
  exact hd

private def schemeDef_74 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SchemesCurvesNs174 X'} {s s' : SchemesCurvesNs174 X} (ht : t = t') (hs : s = s')
    (D : SchemesCurvesNs506 g t s) : SchemesCurvesNs506 g t' s' := by
  subst ht
  subst hs
  exact D

private theorem schemes_curves_prop_of_ideal_scheme_lem_448 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : SchemesCurvesDataNs p I m E} {a' b' : SchemesCurvesDataNs p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : SchemesCurvesNs138 g a'.schemesCurvesDef_138.toSchemesCurvesNs174 a.schemesCurvesDef_138.toSchemesCurvesNs174) :
    SchemesCurvesNs138 g b'.schemesCurvesDef_138.toSchemesCurvesNs174 b.schemesCurvesDef_138.toSchemesCurvesNs174 := by
  subst ha
  subst ha'
  exact H

def SchemeStruct32 : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth mvpolyPolyIdealDef_20] [AlgebraicGeometry.LocallyOfFiniteType mvpolyPolyIdealDef_20]
    [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492] [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (q : Y ⟶ X),
    IsPullback q polynomial_rings_eq_lem_6492 mvpolyPolyIdealDef_20 (schemesCurvesDef_646 k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        idealAbsDef_28 L polynomial_rings_eq_lem_6492 r (I.comap q) = (idealAbsDef_28 k mvpolyPolyIdealDef_20 r I).comap q

theorem schemes_curves_prop_of_deriv_scheme_lem (hderiv : SchemeStruct32.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth mvpolyPolyIdealDef_20] [AlgebraicGeometry.LocallyOfFiniteType mvpolyPolyIdealDef_20]
    [AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492] [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (q : Y ⟶ X) (hq : IsPullback q polynomial_rings_eq_lem_6492 mvpolyPolyIdealDef_20 (schemesCurvesDef_646 k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    idealIdealSchemeDef_16 L polynomial_rings_eq_lem_6492 (I.comap q) m = (idealIdealSchemeDef_16 k mvpolyPolyIdealDef_20 I m).comap q := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_424, schemes_curves_eq_of_ideal_scheme_lem_424, sum_le_of_ideal_scheme_lem, sum_le_of_ideal_scheme_lem, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_128]
  refine iSup_congr fun c => ?_
  rw [← schemes_curves_eq_of_ideal_scheme_lem_626 q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y mvpolyPolyIdealDef_20 polynomial_rings_eq_lem_6492 q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]

namespace SchemesCurvesDataNs

theorem schemes_curves_prop_of_ideal_scheme_lem_172 {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : SchemesCurvesDataNs p I m E)
    (u : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : SchemesCurvesDataNs p' I' m' E')
    (u' : SchemesCurvesDataNs (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : IdealSchemeStruct56.{u})
    (D : SchemesCurvesNs506 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (D' : SchemesCurvesNs506 D.schemesCurvesDef_12 u'.schemesCurvesDef_138.toSchemesCurvesNs174 u.schemesCurvesDef_138.toSchemesCurvesNs174) :
    SchemesCurvesNs138 g ((s'.schemesCurvesDef_40 u' hinv).schemesCurvesDef_138.toSchemesCurvesNs174)
      ((s.schemesCurvesDef_40 u hinv).schemesCurvesDef_138.toSchemesCurvesNs174) :=
  SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_756 (g := g) s.toSchemesCurvesNs430 u.toSchemesCurvesNs430 s'.toSchemesCurvesNs430
    u'.toSchemesCurvesNs430 D D'

end SchemesCurvesDataNs

namespace SchemesCurvesNs182

variable (S : SchemesCurvesNs932.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  (t : SchemesCurvesDataNs (S.injDef L f).schemesCurvesDef_52 (S.injDef L f).ideal
      (S.injDef L f).mult (S.injDef L f).boundary)

theorem schemes_curves_eq_lem_3812
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174) :
    t.length = s.length := by
  have h : t.schemesCurvesDef_138.length = s.schemesCurvesDef_138.length := D.length_eq
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesDataNs.schemes_curves_eq_lem_2562] at h
  exact h

noncomputable def schemesCurvesDef_74
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174) :
    t.obj t.length ⟶ s.obj s.length :=
  D.schemesCurvesDef_12

theorem schemes_curves_eq_lem_3898
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174) :
    schemesCurvesDef_74 S L f s t D = D.schemesCurvesDef_12 := rfl

@[reducible] noncomputable def idealIdealDef_64
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (CoreArithmeticNs428 : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  CoreArithmeticNs428.map (fun A => A.comap (schemesCurvesDef_74 S L f s t D))

theorem schemes_curves_prop_of_deriv_lem_16
    (D : SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))]
    (hderiv : SchemeStruct32.{u}) (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u}) (IsAbsLtPred38 : SchemesCurvesNs54.{u}) (j : ℕ)
    (hspec : SchemesCurvesNs880 P j (A j) IsAbsLtPred38)
    (T T' : SchemesCurvesNs932.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52))
    (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (h_supp_mem_hyp_60 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.injDef L f).CoreArithmeticModelNs)
    (h_eq_hyp_4800 : ∀ x : ↥(S.injDef L f).scheme,
      idealIdealDef_62 (S.injDef L f).ideal x ≤ ((S.injDef L f).mult : ℕ∞))
    (h_step_hyp_47464 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).dim ≤ T.dim)
    (hP : P (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).CoreArithmeticModelNs)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ CoreArithmeticNs1746 ∈ (s.boundary s.length).take keep,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (CoreArithmeticNs1746.support : Set ↥(s.obj s.length)) = ∅)
    (h_le_hyp_68 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).dim)
    (h_step_hyp_4602 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).CoreArithmeticModelNs)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (idealIdealDef_64 S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (h_step_hyp_61926 : ∀ CoreArithmeticNs1746 ∈ (t.boundary t.length).take keep,
      IsIdealAbsIdealIffPred2 (t.ideal t.length) (S.injDef L f).mult ∩
        (CoreArithmeticNs1746.support : Set ↥(t.obj t.length)) = ∅)
    (h_step_hyp_15584 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).CoreArithmeticModelNs)
    (hPb : P ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).dim)
    (h_step_hyp_55252 : ∀ x : ↥((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).scheme,
      idealIdealDef_62 ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).ideal x ≤
        ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).mult : ℕ∞))
    (h_step_hyp_52604 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).schemesCurvesDef_52,
      ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).IsSchemesCurvesPropPred64 hft) :
    Nonempty (SchemesCurvesNs506 (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      (SchemesCurvesNs346.idealDef_188 hinv T' (fun S' _ i => A i S') (S.injDef L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.schemesCurvesDef_12)
        keep j).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => A i S') S s extra keep
        j).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  classical
  have hlen : t.length = s.length := schemes_curves_eq_lem_3812 S L f s t D
  have hm' : 1 ≤ (S.injDef L f).mult := hm
  have hbe : idealIdealDef_64 S L f s t D extra = extra.map (fun A => A.comap D.schemesCurvesDef_12) := rfl
  obtain ⟨h_step_hyp_51912, heq1, -⟩ :=
    SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P A IsAbsLtPred38 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep h_finite_hyp_148 hdim hP hVc hj hsep
  obtain ⟨h_step_hyp_25480, heq2, -⟩ :=
    SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T' P A IsAbsLtPred38 j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.injDef L f) hV' hm' h_eq_hyp_4800 t (idealIdealDef_64 S L f s t D extra) keep
      h_finite_hyp_58 h_le_hyp_68 hP' h_step_hyp_4602 hj' h_step_hyp_61926
  have hcz : CharZero S.base := hV.charZero
  have h_step_hyp_48440 : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.schemesCurvesDef_52 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have h_step_hyp_34490 : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_step_hyp_4602.smooth
  have h_finite_hyp_30 : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.schemesCurvesDef_52 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    h_finite_hyp_148
  have h_finite_hyp_46 : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_finite_hyp_58
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 t.length)
      (s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 t.length)
      (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)) :=
    schemes_curves_le_of_scheme_lem_22
      (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
      t.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174 t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have h_eq_hyp_7124 := schemes_curves_eq_of_scheme_lem_1160 s.schemesCurvesDef_138.toSchemesCurvesNs174 hlen hbase
  have h_eq_hyp_5198 := h_eq_hyp_7124.paste_vert
    (IsPullback.of_hasPullback S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f))
  have e1 : t.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 t.length = t.proj t.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_2364 t t.length
  have e2 : s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 s.length = s.proj s.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_2364 s s.length
  have hsq : IsPullback D.schemesCurvesDef_12 (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52)
      (s.proj s.length ≫ S.schemesCurvesDef_52) (schemesCurvesDef_646 S.base L f) := by
    rw [← e1, ← e2]
    exact h_eq_hyp_5198
  have h_step_hyp_57098 : IsPullback D.schemesCurvesDef_12 (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52)
      (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52
      (schemesCurvesDef_646 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).base L f),
        (e.hom ≫ pullback.fst (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52
            (schemesCurvesDef_646 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).base L f) = D.schemesCurvesDef_12) ∧
          (e.hom ≫ pullback.snd (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52
              (schemesCurvesDef_646 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).base L f)
            = t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52) :=
    ⟨h_step_hyp_57098.isoPullback, h_step_hyp_57098.isoPullback_hom_fst, h_step_hyp_57098.isoPullback_hom_snd⟩
  have h_step_hyp_12418 : IsIso ι.hom := inferInstance
  have h_step_hyp_37580 : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have h_surj_hyp_52 : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have log_height_le_lem_26 := (SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_512 s).schemes_curves_exists_lem_46
  have hpi := SchemesCurvesDataNs.schemes_curves_eq_of_ideal_lem_170 (d := s.toSchemesCurvesNs430) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)) t D log_height_le_lem_26
    t.length le_rfl
  have hpb := SchemesCurvesDataNs.schemes_curves_eq_lem_1220 (d := s.toSchemesCurvesNs430) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)) t D h_supp_mem_hyp_60 h_step_hyp_47464
    t.length le_rfl
  have matrix_linear_eq_lem_7668 : SchemesCurvesDataNs.schemesCurvesDef_724 (q := (S.injDef L f).schemesCurvesDef_52)
      (g := pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toSchemesCurvesNs430) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.schemesCurvesDef_12 := rfl
  have h_step_hyp_3186 : t.ideal t.length = (s.ideal s.length).comap D.schemesCurvesDef_12 := by
    refine hpi.trans ?_
    rw [SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_564 s t.length (le_of_eq hlen),
      SchemesCurvesDataNs.schemes_curves_eq_lem_1314 s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) matrix_linear_eq_lem_7668
  have h_step_hyp_63418 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.schemesCurvesDef_12) := by
    refine hpb.trans ?_
    rw [SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_738 s t.length (le_of_eq hlen),
      SchemesCurvesDataNs.schemes_curves_eq_lem_204 s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) matrix_linear_eq_lem_7668
  have h_step_hyp_50722 := schemes_curves_prop_of_deriv_scheme_lem hderiv S.base L f
    (s.proj s.length ≫ S.schemesCurvesDef_52) (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52)
    D.schemesCurvesDef_12 hsq (s.ideal s.length) S.mult
  have coreArithmeticDef_2274 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
        (idealIdealDef_64 S L f s t D extra) keep).ideal
      = ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).ideal.comap ι.hom := by
    have hA : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).ideal.comap ι.hom
        = (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148).comap D.schemesCurvesDef_12 := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (SchemesCurvesNs932.schemes_curves_eq_lem_98 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.schemesCurvesDef_12)
        (SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 S s h_finite_hyp_148 extra keep)
    have hB : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
          (idealIdealDef_64 S L f s t D extra) keep).ideal
        = (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148).comap D.schemesCurvesDef_12 := by
      rw [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 (S.injDef L f) t h_finite_hyp_58 (idealIdealDef_64 S L f s t D extra) keep,
        SchemesCurvesNs182.schemes_curves_eq_lem_3034 (S.injDef L f) t h_finite_hyp_58, SchemesCurvesNs182.schemes_curves_eq_lem_3034 S s h_finite_hyp_148,
        h_step_hyp_3186]
      exact h_step_hyp_50722
    exact hB.trans hA.symm
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
        (idealIdealDef_64 S L f s t D extra) keep).boundary
      = (((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).boundary).map
          (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap ι.hom) := by
    have r1 : (((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).boundary).map
          (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.schemesCurvesDef_12) := by
      refine Eq.trans (congrArg (fun l => l.map (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap ι.hom))
        (SchemesCurvesNs932.schemes_curves_eq_lem_1090
          (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep) L f)) ?_
      refine Eq.trans (schemes_curves_eq_of_ideal_scheme_lem_468 ι.hom
        (pullback.fst (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52
          (schemesCurvesDef_646 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).base L f))
        (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.schemesCurvesDef_12))
        (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s h_finite_hyp_148 extra keep)
    have r2 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
          (idealIdealDef_64 S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.schemesCurvesDef_12) := by
      refine Eq.trans (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 (S.injDef L f) t h_finite_hyp_58
        (idealIdealDef_64 S L f s t D extra) keep) ?_
      exact schemes_curves_eq_of_ideal_scheme_lem_448 D.schemesCurvesDef_12 extra (s.boundary s.length)
        (idealIdealDef_64 S L f s t D extra) (t.boundary t.length) keep hbe h_step_hyp_63418
    exact r2.trans r1.symm
  have h_step_hyp_1710 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).schemeDef_36
        (t.obj t.length)
        (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
          (idealIdealDef_64 S L f s t D extra) keep).schemesCurvesDef_52 ι.hom
      = SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58 (idealIdealDef_64 S L f s t D extra) keep :=
    schemes_curves_eq_of_ideal_scheme_lem_148 _ coreArithmeticDef_2274.symm rfl supp_coeff_le_of_mvpoly_poly_lem_80.symm
  have h_finite_hyp_210 : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52 := hVc.val_fld_6262
  have h_step_hyp_37896 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).IsSchemesCurvesIffPred20 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc
  have hD1 : (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).IsSchemesCurvesPropPred64 h_finite_hyp_210 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s h_finite_hyp_148 extra keep hVc
  have hj1 : j < (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s h_finite_hyp_148 extra keep)).symm
  have h_eq_hyp_3152 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr h_step_hyp_55252
  have h_step_hyp_9716 : ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).boundary.length
      = (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).boundary.length :=
    (congrArg List.length
      (SchemesCurvesNs932.schemes_curves_eq_lem_1090 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep) L f)).trans
      (List.length_map _)
  have h_lt_hyp_806 :
      j < ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f).boundary.length :=
    lt_of_lt_of_eq hj1 h_step_hyp_9716.symm
  have hbc := hspec.schemes_curves_prop_lem_828 (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)
    hVc hP h_step_hyp_37896 hD1 hj1 L f h_step_hyp_15584 hPb h_eq_hyp_3152 (h_step_hyp_52604 h_step_hyp_15584.val_fld_6262) h_lt_hyp_806
  have h_step_hyp_5546 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).IsSchemesCurvesIffPred20 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (S.injDef L f) hV' hm' h_eq_hyp_4800 t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep h_step_hyp_4602
  have h_step_hyp_60620 : (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).IsSchemesCurvesPropPred64 h_step_hyp_4602.val_fld_6262 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (S.injDef L f) hV' hm' h_eq_hyp_4800 t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep h_step_hyp_4602
  have hj2 : j < (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 (S.injDef L f) t h_finite_hyp_58
        (idealIdealDef_64 S L f s t D extra) keep)).symm
  have h_eq_hyp_994 := @SchemesCurvesNs880.schemes_curves_prop_of_surj_scheme_lem P j (A j) IsAbsLtPred38 hspec
    ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f) h_step_hyp_15584 hPb h_eq_hyp_3152
    (h_step_hyp_52604 h_step_hyp_15584.val_fld_6262) h_lt_hyp_806 (t.obj t.length)
    (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep).schemesCurvesDef_52
    ι.hom h_step_hyp_37580 h_surj_hyp_52 hsnd
    (schemes_curves_prop_lem_324 h_step_hyp_1710 h_step_hyp_4602) (schemes_curves_prop_lem_1088 P h_step_hyp_1710 hP')
    (schemes_curves_prop_lem_1194 h_step_hyp_1710 h_step_hyp_5546)
    (schemes_curves_prop_lem_480 h_step_hyp_1710 _ _ h_step_hyp_60620)
    (schemes_curves_lt_lem_58 h_step_hyp_1710 hj2)
  have h_step_hyp_51266 : SchemesCurvesNs138 ι.hom
      (A j (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
        (idealIdealDef_64 S L f s t D extra) keep)).toSchemesCurvesNs174
      (A j ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).injDef L f)).toSchemesCurvesNs174 :=
    schemes_curves_prop_of_scheme_lem_676 (A j) h_step_hyp_1710 (HEq.refl ι.hom) h_eq_hyp_994
  have hcomp := schemes_curves_prop_of_scheme_lem_532 hfst (h_step_hyp_51266.comp hbc)
  have h_step_hyp_608 := (hcomp.schemes_curves_prop_of_scheme_lem_502 (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _).symm).schemes_curves_prop_of_scheme_lem_594
    (SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _).symm
  have val_fld_2826 := SchemesCurvesNs430.schemes_curves_eq_lem_274
    (SchemesCurvesNs430.schemesCurvesDef_538 (A j (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep)).toSchemesCurvesNs174)
    (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult (s.boundary s.length) h_step_hyp_51912
  have val_fld_1674 := SchemesCurvesNs430.schemes_curves_eq_lem_274
    (SchemesCurvesNs430.schemesCurvesDef_538 (A j (SchemesCurvesNs504.idealDef_54 (S.injDef L f) t h_finite_hyp_58
      (idealIdealDef_64 S L f s t D extra) keep)).toSchemesCurvesNs174)
    (t.proj t.length ≫ (S.injDef L f).schemesCurvesDef_52) (t.ideal t.length) (S.injDef L f).mult
    (t.boundary t.length) h_step_hyp_25480
  have val_fld_5152 := schemeDef_74 val_fld_1674.symm val_fld_2826.symm h_step_hyp_608.schemeDef_22
  have main := schemes_curves_prop_of_ideal_scheme_lem_448 heq1.symm heq2.symm
    (SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_172
      (pullback.fst S.schemesCurvesDef_52 (schemesCurvesDef_646 S.base L f)) s _ t _ hinv D val_fld_5152)
  exact ⟨main.schemeDef_22⟩

end SchemesCurvesNs182

end SchemesCurvesNs936

end
