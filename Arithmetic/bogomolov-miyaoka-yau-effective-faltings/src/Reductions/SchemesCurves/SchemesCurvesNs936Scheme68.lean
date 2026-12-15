import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs470
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppStruct10
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936RoundSchemesCurves464
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private def schemeDef_68 {T : SchemesCurvesNs932.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) : SchemesCurvesNs470 T g where
  scheme_fld_32 := T.scheme
  scheme_fld_8 := Y
  IsPrimeCoeffLtPred := 𝟙 T.scheme
  schemesCurvesDef_52 := T.schemesCurvesDef_52
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  prop_fld_1664 := Category.id_comp T.schemesCurvesDef_52
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem schemes_curves_eq_of_ideal_scheme_lem_838 (hinv : IdealSchemeStruct56.{u}) (F : SchemesCurvesNs54.{u}) (n : ℕ)
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : SchemeStruct62 hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    idealIdealDef_62 (A.comap g) y = idealIdealDef_62 A (g.base y) :=
  SchemesCurvesNs470.schemes_curves_eq_of_ideal_lem_208 (schemeDef_68 g hT) hT hbc.order A y

theorem schemes_curves_eq_of_scheme_lem_258 (hinv : IdealSchemeStruct56.{u})
    (F : SchemesCurvesNs54.{u}) (n : ℕ) (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : SchemeStruct62 hinv F n T g k' q)
    (h : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅) :
    IsIdealAbsIdealIffPred2 (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (schemes_curves_iff_of_ideal_lem_38 (T.ideal.comap g) T.mult y).1 hy
  rw [schemes_curves_eq_of_ideal_scheme_lem_838 hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (schemes_curves_iff_of_ideal_lem_38 T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem schemes_curves_eq_lem_2926 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56) (i : ℕ) :
    T.artinGaloisDef_40 s i =
      SchemesCurvesNs932.mk T.base (s.IsAbsEqPred4 i) (s.schemesCurvesDef_52 i ≫ T.schemesCurvesDef_52) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem SchemesCurvesNs584.schemes_curves_le_lem_410 (ideal_iff_lem_88 : SchemesCurvesNs584.{u})
    (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    schemeSchemeDef_8 (s.obj s.length) ≤ T.dim :=
  ideal_iff_lem_88.prop_fld_70 T hT s.schemesCurvesDef_138 s.length le_rfl

theorem SchemesCurvesNs584.schemes_curves_prop_lem_990 (ideal_iff_lem_88 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (hT : T.CoreArithmeticModelNs) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (SchemesCurvesNs932.mk T.base (s.obj s.length) (s.proj s.length ≫ T.schemesCurvesDef_52)
      (s.ideal s.length) T.mult (s.boundary s.length)).CoreArithmeticModelNs := by
  have h := ideal_iff_lem_88.prop_fld_2056 T hT s.schemesCurvesDef_138 s.length le_rfl
  rw [schemes_curves_eq_lem_2926 T s.schemesCurvesDef_138 s.length,
    schemes_curves_eq_of_ideal_scheme_lem_988 s s.length] at h
  exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_454 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (SchemesCurvesNs932.mk k X p I₁ m₁ E).CoreArithmeticModelNs) : (SchemesCurvesNs932.mk k X p I₂ m₂ E).CoreArithmeticModelNs := by
  subst hI
  subst hm
  exact h

def SchemesCurvesNs654.schemesCurvesDef_354 {T T' : SchemesCurvesNs932.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hdim : schemeSchemeDef_8 (s.obj s.length) ≤ T.dim)
    (zmodDef_48 : (SchemesCurvesNs932.mk T.base (s.obj s.length) (s.proj s.length ≫ T.schemesCurvesDef_52)
      (s.ideal s.length) T.mult (s.boundary s.length)).CoreArithmeticModelNs) :
    SchemesCurvesNs470 T g where
  scheme_fld_32 := s.obj s.length
  scheme_fld_8 := s'.obj s'.length
  IsPrimeCoeffLtPred := s.proj s.length
  schemesCurvesDef_52 := s.proj s.length ≫ T.schemesCurvesDef_52
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.schemesCurvesDef_12
  top := s'.proj s'.length
  prop_fld_1664 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.schemes_curves_prop_lem_648
    rwa [schemes_curves_eq_of_ideal_scheme_lem_988, schemes_curves_eq_of_ideal_scheme_lem_988] at h
  valid := zmodDef_48

theorem schemes_curves_prop_lem_1410 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_le_hyp_6184 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_step_hyp_5120 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_11126 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12)) :
    idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 := by
  have ideal_iff_lem_88 := hG.val_fld_4510
  have h_step_hyp_34806 := SchemesCurvesNs584.schemes_curves_le_lem_410 ideal_iff_lem_88 T hT s
  have h_eq_hyp_3272 := SchemesCurvesNs584.schemes_curves_prop_lem_990 ideal_iff_lem_88 T hT s
  have h_eq_hyp_86 := SchemesCurvesNs584.schemes_curves_prop_lem_990 ideal_iff_lem_88 T' hT' s'
  have h_eq_hyp_8090 := schemes_curves_prop_of_ideal_scheme_lem_454 h_step_hyp_60800 h_step_hyp_6248 h_eq_hyp_86
  have h_eq_hyp_1326 := hbc.val_fld_6288 (SchemesCurvesNs654.schemesCurvesDef_354 g s s' c h_step_hyp_34806 h_eq_hyp_3272)
    (s'.boundary s'.length) h_step_hyp_56038.symm h_eq_hyp_8090
  have h0 : idealDef_228 T' s' = IsIdealIdealExistsPred6 (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : idealDef_228 T s = IsIdealIdealExistsPred6 (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, h_step_hyp_60800]
  exact h_eq_hyp_1326

theorem schemes_curves_prop_lem_174 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12)) :
    schemesCurvesDef_534 T' s' ≤ schemesCurvesDef_534 T s := by
  have key : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  have hvalid : (SchemesCurvesNs932.mk T.base (s.obj s.length) (s.schemesCurvesDef_138.schemesCurvesDef_454 s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).CoreArithmeticModelNs :=
    hG.val_fld_4510.prop_fld_2056 T hT s.schemesCurvesDef_138 s.length le_rfl
  have h_step_hyp_30152 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      idealIdealDef_62 (J.comap c.schemesCurvesDef_12) y = idealIdealDef_62 J (c.schemesCurvesDef_12.base y) :=
    hbc.order (s.obj s.length) (s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 s.length)
      (s.schemesCurvesDef_138.schemesCurvesDef_454 s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (SchemesCurvesNs590.schemes_curves_eq_lem_2644 s.schemesCurvesDef_138 s.length).symm
      (s'.obj s'.length) c.schemesCurvesDef_12 (s'.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 s'.length)
      c.schemes_curves_prop_lem_648
  have h_eq_hyp_1326 : ∀ y : ↥(s'.obj s'.length),
      idealIdealDef_62 (idealDef_228 T' s') y ≤ (schemesCurvesDef_534 T s : ℕ∞) := by
    intro y
    have h1 : idealIdealDef_62 (idealDef_228 T' s') y
        = idealIdealDef_62 (idealDef_228 T s) (c.schemesCurvesDef_12.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => idealIdealDef_62 I y) key).trans
        (h_step_hyp_30152 (idealDef_228 T s) y)
    exact le_of_eq_of_le h1
      (schemes_curves_le_lem_214 hG hT s (c.schemesCurvesDef_12.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ idealIdealDef_62 (idealDef_228 T' s') x}
      ≤ schemesCurvesDef_534 T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (schemesCurvesDef_534 T s : ℕ∞) := hy.trans (h_eq_hyp_1326 y)
  exact_mod_cast hcast

private theorem schemes_curves_le_of_ideal_scheme_lem_120 {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ idealIdealDef_62 N x → m ≤ K) :
    IsIdealAbsSchemeExistsPred N S ≤ K := by
  unfold IsIdealAbsSchemeExistsPred
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, h_step_hyp_62116⟩ := hmem
  exact h m x hx h_step_hyp_62116

theorem schemes_curves_prop_lem_1486 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12)) :
    schemesCurvesDef_656 T' s' ≤ schemesCurvesDef_656 T s := by
  have ideal_iff_lem_88 := hG.val_fld_4510
  have h_step_hyp_34806 := SchemesCurvesNs584.schemes_curves_le_lem_410 ideal_iff_lem_88 T hT s
  have h_eq_hyp_3272 := SchemesCurvesNs584.schemes_curves_prop_lem_990 ideal_iff_lem_88 T hT s
  have h_step_hyp_4540 : ∀ (h_step_hyp_44516 : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      idealIdealDef_62 (h_step_hyp_44516.comap c.schemesCurvesDef_12) y = idealIdealDef_62 h_step_hyp_44516 (c.schemesCurvesDef_12.base y) :=
    fun h_step_hyp_44516 y =>
      SchemesCurvesNs470.schemes_curves_eq_of_ideal_lem_208 (SchemesCurvesNs654.schemesCurvesDef_354 g s s' c h_step_hyp_34806 h_eq_hyp_3272) hT
        hbc.order h_step_hyp_44516 y
  have hNM : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  have h_eq_hyp_1326 : schemesCurvesDef_656 T' s' =
      IsIdealAbsSchemeExistsPred (idealDef_228 T' s') (IsIdealAbsIdealIffPred2 (s'.ideal s'.length) T'.mult) := rfl
  rw [h_eq_hyp_1326]
  refine schemes_curves_le_of_ideal_scheme_lem_120 _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : idealIdealDef_62 (s'.ideal s'.length) x' = idealIdealDef_62 (s.ideal s.length) (c.schemesCurvesDef_12.base x') :=
    (congrArg (fun I => idealIdealDef_62 I x') h_step_hyp_60800).trans (h_step_hyp_4540 (s.ideal s.length) x')
  have h_step_hyp_828 : idealIdealDef_62 (idealDef_228 T' s') x'
      = idealIdealDef_62 (idealDef_228 T s) (c.schemesCurvesDef_12.base x') :=
    (congrArg (fun I => idealIdealDef_62 I x') hNM).trans (h_step_hyp_4540 (idealDef_228 T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ idealIdealDef_62 (s'.ideal s'.length) x' :=
    (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx'
  have h_eq_hyp_3004 : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [h_step_hyp_6248]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ idealIdealDef_62 (s.ideal s.length) (c.schemesCurvesDef_12.base x') :=
    h_eq_hyp_3004.trans_le (h1.trans_eq hEq1)
  have h_step_hyp_59856 : c.schemesCurvesDef_12.base x' ∈ IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult :=
    (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 h3
  have hle := schemes_curves_le_lem_422 hG hT s (c.schemesCurvesDef_12.base x') h_step_hyp_59856
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) := (hm.trans_eq h_step_hyp_828).trans hle
  exact_mod_cast hfin

private theorem abs_exists_of_ideal_lem_10 {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      idealIdealDef_62 N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y} : ℕ) : ℕ∞)) :
    (IsIdealAbsIdealIffPred2 N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y})).Nonempty := by
  have coeff_ne_zero_of_val_lem : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ idealIdealDef_62 N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
  exact ⟨y, (schemes_curves_iff_of_ideal_lem_38 N _ y).2 hy⟩

theorem schemes_curves_prop_lem_428 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hcont : IsSchemesCurvesPropPred76 T' s') : IsSchemesCurvesPropPred76 T s := by
  have hle : schemesCurvesDef_534 T' s' ≤ schemesCurvesDef_534 T s :=
    schemes_curves_prop_lem_174 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s'
      c h_step_hyp_60800 h_step_hyp_56038
  unfold IsSchemesCurvesPropPred76 at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [h_step_hyp_6248] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      idealIdealDef_62 (idealDef_228 T s) x ≤ ((schemesCurvesDef_534 T s : ℕ) : ℕ∞) :=
    fun x => schemes_curves_le_lem_214 hG hT s x
  exact abs_exists_of_ideal_lem_10 (idealDef_228 T s) (c.schemesCurvesDef_12.base x') hbound

theorem schemes_curves_prop_lem_62 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hcont : IsSchemesCurvesPropPred40 T' s') : IsSchemesCurvesPropPred40 T s := by
  have hle : schemesCurvesDef_656 T' s' ≤ schemesCurvesDef_656 T s :=
    schemes_curves_prop_lem_1486 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc
      s s' c h_step_hyp_60800 h_step_hyp_56038
  unfold IsSchemesCurvesPropPred40 at hcont ⊢
  omega

private theorem schemes_curves_eq_of_ideal_scheme_lem_72 {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]

private theorem schemes_curves_eq_of_ideal_scheme_lem_460 {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (schemes_curves_eq_of_ideal_scheme_lem_72 f N₁ N₂ _ _).symm

theorem schemes_curves_prop_lem_1040 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A : SchemesCurvesNs54.{u}) (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (h_step_hyp_12574 : schemesCurvesDef_656 T' s' = schemesCurvesDef_656 T s) :
    idealDef_144 T' s' = (idealDef_144 T s).comap c.schemesCurvesDef_12 := by
  have hNM := schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68
    h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  unfold idealDef_144
  exact schemes_curves_eq_of_ideal_scheme_lem_460 _ _ _ _ _ T'.mult T.mult (schemesCurvesDef_656 T' s') (schemesCurvesDef_656 T s)
    hNM h_step_hyp_60800 h_step_hyp_6248 h_step_hyp_12574

private theorem schemes_curves_eq_of_ideal_lem_344 (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (idealDef_128 T s J μ).dim ≤ T.dim)
    (h : idealDef_44 s J μ (rc (idealDef_128 T s J μ) hd) = none) :
    idealDef_188 hinv T rc s J μ = s := by
  have h1 : idealDef_188 hinv T rc s J μ = idealDef_28 hinv s J μ (rc (idealDef_128 T s J μ) hd) := by
    unfold idealDef_188
    exact dif_pos hd
  rw [h1]
  unfold idealDef_28
  rw [h]

private theorem schemes_curves_eq_of_ideal_lem_388 (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (idealDef_128 T s J μ).dim ≤ T.dim)
    (d : SchemesCurvesDataNs (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : idealDef_44 s J μ (rc (idealDef_128 T s J μ) hd) = some d) :
    idealDef_188 hinv T rc s J μ = s.schemesCurvesDef_40 d hinv := by
  have h1 : idealDef_188 hinv T rc s J μ = idealDef_28 hinv s J μ (rc (idealDef_128 T s J μ) hd) := by
    unfold idealDef_188
    exact dif_pos hd
  rw [h1]
  unfold idealDef_28
  rw [h]

private def idealDef_100 (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : schemeSchemeDef_8 (s.obj s.length) ≤ T.dim)
    (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs) :
    SchemesCurvesNs470 T g where
  scheme_fld_32 := s.obj s.length
  scheme_fld_8 := s'.obj s'.length
  IsPrimeCoeffLtPred := s.proj s.length
  schemesCurvesDef_52 := s.proj s.length ≫ T.schemesCurvesDef_52
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.schemesCurvesDef_12
  top := s'.proj s'.length
  prop_fld_1664 := rfl
  dim_le := hdim
  isPullback := by
    have h := c.schemes_curves_prop_lem_648
    rwa [schemes_curves_eq_of_ideal_scheme_lem_988, schemes_curves_eq_of_ideal_scheme_lem_988] at h
  valid := matrix_eq_zero_lem_168

private theorem schemes_curves_prop_of_ideal_scheme_lem_292 {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (s' : SchemesCurvesDataNs q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : SchemesCurvesNs590 (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : SchemesCurvesDataNs (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (h_eq_hyp_310 : idealDef_44 s J μ σ = some d) (h_step_hyp_53474 : idealDef_44 s' K ν σ' = some d')
    (cc : SchemesCurvesNs654 f σ'.toSchemesCurvesNs174 σ.toSchemesCurvesNs174) :
    Nonempty (SchemesCurvesNs654 f d'.schemesCurvesDef_28 d.schemesCurvesDef_28) := by
  classical
  by_cases hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).SchemesCurvesNs808 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ').SchemesCurvesNs808 (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : idealDef_44 s J μ σ = some ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).idealSchemeDef_92
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold idealDef_44
        exact dif_pos hm
      have matrix_linear_eq_zero_lem_1192 : idealDef_44 s' K ν σ' = some ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ').idealSchemeDef_92
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold idealDef_44
        exact dif_pos hm'
      have h_diff_on_diff_hyp_6 := Option.some.inj (h_eq_hyp_310.symm.trans he)
      have hdd' := Option.some.inj (h_step_hyp_53474.symm.trans matrix_linear_eq_zero_lem_1192)
      subst h_diff_on_diff_hyp_6
      subst hdd'
      exact ⟨SchemesCurvesNs654.toData2 cc⟩
    · have hnone : idealDef_44 s' K ν σ' = none := by
        unfold idealDef_44
        exact dif_neg hm'
      exact absurd (h_step_hyp_53474.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : idealDef_44 s J μ σ = none := by
      unfold idealDef_44
      exact dif_neg hm
    exact absurd (h_eq_hyp_310.symm.trans hnone) (Option.some_ne_none d)

theorem schemes_curves_prop_lem_268 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (h_step_hyp_52310 : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_736 : T'.mult = T.mult) (h_step_hyp_5120 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_11126 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_23542 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (hJ' : (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ).CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥(s.obj s.length), idealIdealDef_62 J x ≤ (μ : ℕ∞))
    (h_step_hyp_1004 : ∀ (h : (idealDef_128 T s J μ).dim ≤ T.dim)
      (h' : (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ).dim ≤ T'.dim),
      idealDef_44 s J μ (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) h) = none ↔
        idealDef_44 s' (J.comap c.schemesCurvesDef_12) μ
          (IsSchemesCurvesLePred30 T' A (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ) h') = none) :
    Nonempty (SchemesCurvesNs654 g
      (idealDef_188 hinv T' (IsSchemesCurvesLePred30 T' A) s' (J.comap c.schemesCurvesDef_12) μ).schemesCurvesDef_138.toSchemesCurvesNs174
      (idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  classical
  have ideal_iff_lem_88 := hG.val_fld_4510
  have h_step_hyp_34806 : schemeSchemeDef_8 (s.obj s.length) ≤ T.dim :=
    SchemesCurvesNs584.schemes_curves_le_lem_410 ideal_iff_lem_88 T hT s
  have h_step_hyp_34254 : schemeSchemeDef_8 (s'.obj s'.length) ≤ T'.dim :=
    SchemesCurvesNs584.schemes_curves_le_lem_410 ideal_iff_lem_88 T' hT' s'
  have h_step_hyp_10568 : schemeSchemeDef_8 (s'.obj s'.length) ≤ n := le_trans h_step_hyp_34254 h_le_hyp_68
  have hd : (idealDef_128 T s J μ).dim ≤ T.dim := h_step_hyp_34806
  have hd' : (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ).dim ≤ T'.dim := h_step_hyp_34254
  have hiff := h_step_hyp_1004 hd hd'
  cases hq : idealDef_44 s J μ (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) hd) with
  | none =>
      have norm_le_lem_540 : idealDef_44 s' (J.comap c.schemesCurvesDef_12) μ
          (IsSchemesCurvesLePred30 T' A (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ) hd') = none := hiff.mp hq
      rw [schemes_curves_eq_of_ideal_lem_344 hinv T (IsSchemesCurvesLePred30 T A) s J μ hd hq,
        schemes_curves_eq_of_ideal_lem_344 hinv T' (IsSchemesCurvesLePred30 T' A) s' (J.comap c.schemesCurvesDef_12) μ hd' norm_le_lem_540]
      exact ⟨c⟩
  | some d =>
      cases hq' : idealDef_44 s' (J.comap c.schemesCurvesDef_12) μ
          (IsSchemesCurvesLePred30 T' A (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have h_eq_hyp_6812 : SchemesCurvesNs566 c.schemesCurvesDef_12
              (IsSchemesCurvesLePred30 T' A (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ) hd').toSchemesCurvesNs174
              (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) hd).toSchemesCurvesNs174 :=
            hbc.rule (idealDef_100 T T' g s s' c J μ h_step_hyp_34806 matrix_eq_zero_lem_168) h_step_hyp_30152 (s'.boundary s'.length)
              h_step_hyp_56038.symm hJ' h_step_hyp_10568
          obtain ⟨cc⟩ := h_eq_hyp_6812.schemes_curves_nonempty_of_scheme_lem_2
          obtain ⟨e⟩ := schemes_curves_prop_of_ideal_scheme_lem_292 s s' J μ (J.comap c.schemesCurvesDef_12) μ
            c.schemesCurvesDef_12 (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) hd)
            (IsSchemesCurvesLePred30 T' A (idealDef_128 T' s' (J.comap c.schemesCurvesDef_12) μ) hd') d d' hq hq' cc
          rw [schemes_curves_eq_of_ideal_lem_388 hinv T (IsSchemesCurvesLePred30 T A) s J μ hd d hq,
            schemes_curves_eq_of_ideal_lem_388 hinv T' (IsSchemesCurvesLePred30 T' A) s' (J.comap c.schemesCurvesDef_12) μ
              hd' d' hq']
          exact (schemes_curves_prop_of_ideal_scheme_lem_300 g s d s' d' hinv c e).schemes_curves_nonempty_of_scheme_lem_2

private theorem schemes_curves_eq_of_scheme_lem_526 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def idealSchemeDef_22 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).idealSchemeDef_92 (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem schemes_curves_mem_of_ideal_lem_50 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ T.schemesCurvesDef_52) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toSchemesCurvesNs174.length) (z : ↥(σ.toSchemesCurvesNs174.IsAbsEqPred4 j))
    (hz : z ∈ IsIdealAbsIdealIffPred2 (σ.ideal j) μ) :
    (σ.toSchemesCurvesNs174.schemesCurvesDef_52 j).base z ∈ IsIdealAbsIdealIffPred2 J μ := by
  have zmodDef_48 : ∀ l ≤ σ.toSchemesCurvesNs174.length, ((idealDef_128 T s J μ).artinGaloisDef_40 σ l).CoreArithmeticModelNs := by
    intro l hl
    exact hG.val_fld_4510.prop_fld_2056 (idealDef_128 T s J μ) matrix_eq_zero_lem_168 σ l hl
  have hsub := SchemesCurvesNs590.schemes_curves_subset_lem_16
    (schemes_curves_prop_lem_592 hG.val_fld_4510)
    (idealDef_128 T s J μ) σ zmodDef_48 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (Nat.zero_le j)).base z ∈ IsIdealAbsIdealIffPred2 (σ.ideal 0) μ := hsub hz
  rw [σ.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, hinv.schemes_curves_eq_of_ideal_scheme_lem_246 σ.toSchemesCurvesNs174.isoZero J μ] at h0
  have hcomp : (σ.toSchemesCurvesNs174.schemesCurvesDef_52 j).base z
      = (σ.toSchemesCurvesNs174.isoZero.hom).base ((σ.toSchemesCurvesNs174.ideal_prime_eq_zero_lem (Nat.zero_le j)).base z) := by
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214]
    simp
  rw [hcomp]
  exact h0

private theorem schemes_curves_prop_of_ideal_lem_350 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ T.schemesCurvesDef_52) J μ (s.boundary s.length))
    (hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).SchemesCurvesNs808 (s.proj s.length ≫ T.schemesCurvesDef_52)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.schemesCurvesDef_40 (idealSchemeDef_22 s J μ σ hm) hinv).length)
    (z : ↥((s.schemesCurvesDef_40 (idealSchemeDef_22 s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.schemesCurvesDef_40 (idealSchemeDef_22 s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ IsIdealAbsIdealIffPred2 J μ ∧
      ((s.schemesCurvesDef_40 (idealSchemeDef_22 s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (idealSchemeDef_22 s J μ σ hm).length = σ.toSchemesCurvesNs174.length := rfl
  rw [SchemesCurvesDataNs.schemes_curves_le_lem_390, hdl] at hi
  have h_step_hyp_55134 : ∀ j : ℕ, (idealSchemeDef_22 s J μ σ hm).proj j = σ.toSchemesCurvesNs174.schemesCurvesDef_52 j := by
    intro j
    refine Eq.trans (SchemesCurvesDataNs.schemes_curves_eq_lem_3462 (idealSchemeDef_22 s J μ σ hm) j) ?_
    exact SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_924 σ.toSchemesCurvesNs174 j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have h_le_hyp_11494 : 0 < σ.toSchemesCurvesNs174.length := by omega
    have matrix_linear_eq_lem_13028 : z ∈ ((s.schemesCurvesDef_854 (idealSchemeDef_22 s J μ σ hm)).center s.length).support := hz
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3292 s (idealSchemeDef_22 s J μ σ hm)] at matrix_linear_eq_lem_13028
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 matrix_linear_eq_lem_13028
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 hz2
    have h_step_hyp_11988 : (σ.toSchemesCurvesNs174.isoZero.inv).base
        ((eqToHom (SchemesCurvesDataNs.schemes_curves_eq_lem_2416 s (idealSchemeDef_22 s J μ σ hm)
          (le_refl s.length))).base z) ∈ IsIdealAbsIdealIffPred2 (σ.ideal 0) μ :=
      σ.prop_fld_1038 0 h_le_hyp_11494 hz3
    have hx0 := schemes_curves_mem_of_ideal_lem_50 hG hinv T s J μ matrix_eq_zero_lem_168 σ 0 (Nat.zero_le _) _ h_step_hyp_11988
    refine ⟨(eqToHom (SchemesCurvesDataNs.schemes_curves_eq_lem_2416 s (idealSchemeDef_22 s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [SchemesCurvesNs174.schemes_curves_eq_lem_120] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toSchemesCurvesNs174.isoZero.hom).base ((σ.toSchemesCurvesNs174.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1532,
        SchemesCurvesDataNs.schemes_curves_eq_lem_306 s (idealSchemeDef_22 s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have h_le_hyp_4526 : i - s.length < σ.toSchemesCurvesNs174.length := by omega
    have matrix_linear_eq_lem_13028 : z ∈ ((s.schemesCurvesDef_854 (idealSchemeDef_22 s J μ σ         hm)).center i).support := hz
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1592 s (idealSchemeDef_22                          s J μ σ hm) hlt] at matrix_linear_eq_lem_13028
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 matrix_linear_eq_lem_13028
    have hz3 : ((eqToHom (SchemesCurvesDataNs.schemes_curves_eq_lem_2308                   s (idealSchemeDef_22 s J μ σ hm)
        hlt)).base z) ∈ IsIdealAbsIdealIffPred2 (σ.ideal (i - s.length))    μ :=
      σ.prop_fld_1038 (i - s.length) h_le_hyp_4526 hz2
    have hx0 := schemes_curves_mem_of_ideal_lem_50 hG hinv T s J                       μ matrix_eq_zero_lem_168 σ (i - s.length)
      (le_of_lt h_le_hyp_4526) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1532,
      SchemesCurvesDataNs.schemes_curves_eq_lem_376 s (idealSchemeDef_22 s J                        μ σ hm) hlt, h_step_hyp_55134]
    exact schemes_curves_eq_of_scheme_lem_526 _ _ _ z

private theorem schemes_curves_prop_of_ideal_lem_212 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u})
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.CoreArithmeticModelNs)
    (n : ℕ) (A : SchemesCurvesNs54.{u})
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (hempty : IsIdealAbsIdealIffPred2 (J.comap c.schemesCurvesDef_12) μ = ∅)
    (σ : SchemesCurvesNs590 (s.proj s.length ≫ T.schemesCurvesDef_52) J μ (s.boundary s.length))
    (hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 σ).SchemesCurvesNs808 (s.proj s.length ≫ T.schemesCurvesDef_52)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hD : D = s.schemesCurvesDef_40 (idealSchemeDef_22 s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, h_step_hyp_27034⟩ :=
    schemes_curves_prop_of_ideal_lem_350 hG hinv T s J μ matrix_eq_zero_lem_168 σ hm i hi₀ hi z hz
  intro hcon
  rw [h_step_hyp_27034] at hcon
  have hsq : IsPullback c.schemesCurvesDef_12 (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.schemes_curves_prop_lem_648
    rwa [schemes_curves_eq_of_ideal_scheme_lem_988, schemes_curves_eq_of_ideal_scheme_lem_988] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have h_step_hyp_34806 := SchemesCurvesNs584.schemes_curves_le_lem_410 hG.val_fld_4510 T hT s
  have h_eq_hyp_3272 := SchemesCurvesNs584.schemes_curves_prop_lem_990 hG.val_fld_4510 T hT s
  have h_step_hyp_30152 : idealIdealDef_62 (J.comap c.schemesCurvesDef_12) w = idealIdealDef_62 J (c.schemesCurvesDef_12.base w) :=
    SchemesCurvesNs470.schemes_curves_eq_of_ideal_lem_208 (SchemesCurvesNs654.schemesCurvesDef_354 g s s' c h_step_hyp_34806 h_eq_hyp_3272) hT
      hbc.order J w
  have hmem : w ∈ IsIdealAbsIdealIffPred2 (J.comap c.schemesCurvesDef_12) μ := by
    rw [schemes_curves_iff_of_ideal_lem_38, h_step_hyp_30152, hw]
    exact (schemes_curves_iff_of_ideal_lem_38 J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem schemes_curves_prop_lem_54 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (h_step_hyp_52310 : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (h_step_hyp_9242 : T'.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_le_hyp_6184 : T'.dim ≤ n)
    (h_step_hyp_736 : T'.mult = T.mult) (h_step_hyp_5120 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_11126 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_23542 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_41378 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (hempty : IsIdealAbsIdealIffPred2 (J.comap c.schemesCurvesDef_12) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).length)
    (z : ↥((idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).obj i))
    (hz : z ∈ ((idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (idealDef_128 T s J μ).dim ≤ T.dim
  · by_cases hm : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (idealDef_20 T (IsSchemesCurvesLePred30 T A) s J μ hd)).SchemesCurvesNs808
        (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact schemes_curves_prop_of_ideal_lem_212 hG hinv T T' g hT n A hbc s s' c J μ matrix_eq_zero_lem_168 hempty
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s J μ hd) hm (idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ)
        (schemes_curves_prop_lem_126 hinv T (IsSchemesCurvesLePred30 T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : idealDef_44 s J μ (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) hd) = none := by
        unfold idealDef_44
        exact dif_neg hm
      have h1 : idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ
          = idealDef_28 hinv s J μ (IsSchemesCurvesLePred30 T A (idealDef_128 T s J μ) hd) := by
        unfold idealDef_188
        exact dif_pos hd
      have he : idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ = s := by
        rw [h1]
        unfold idealDef_28
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ = s := by
      unfold idealDef_188
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem schemes_curves_eq_of_ideal_lem_216 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    idealDef_188 hinv T rc s J μ = s ∨
      ∃ t : SchemesCurvesDataNs (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult
        (s.boundary s.length), idealDef_188 hinv T rc s J μ = s.schemesCurvesDef_40 t hinv := by
  unfold idealDef_188
  by_cases hd : (idealDef_128 T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold idealDef_28
    cases h_eq_hyp_310 : idealDef_44 s J μ (rc (idealDef_128 T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem schemes_curves_prop_lem_1598 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (matrix_eq_zero_lem_168 : (idealDef_128 T s J μ).CoreArithmeticModelNs)
    (hempty : IsIdealAbsIdealIffPred2 (J.comap c.schemesCurvesDef_12) μ = ∅) :
    Nonempty (SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174
      (idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s J μ).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  rcases schemes_curves_eq_of_ideal_lem_216 hinv T (IsSchemesCurvesLePred30 T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have h_step_hyp_49642 := schemes_curves_prop_lem_54 hG hinv n A B hspec T T' g hT hT' hdim
      h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 J μ matrix_eq_zero_lem_168 hempty
    have h_step_hyp_11108 : (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430
        = s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430 := by
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_806]
      rfl
    have hseq : (s.schemesCurvesDef_40 t hinv).schemesCurvesDef_138.toSchemesCurvesNs174
        = (s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430).schemesCurvesDef_28 :=
      congrArg (fun D : SchemesCurvesNs430 T.scheme => D.schemesCurvesDef_28) h_step_hyp_11108
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.schemesCurvesDef_40 t hinv).length →
        ∀ z : ↥((s.schemesCurvesDef_40 t hinv).obj i), z ∈ ((s.schemesCurvesDef_40 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.schemesCurvesDef_40 t hinv).proj i).base z := by
      rw [← heq]
      exact h_step_hyp_49642
    have h_deriv_hyp_28 : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.schemesCurvesDef_40 t hinv).obj i), z ∈ ((s.schemesCurvesDef_40 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.schemesCurvesDef_40 t hinv).proj i).base z := by
      intro i matrix_linear_eq_zero_lem_1390 hi
      refine h0 i matrix_linear_eq_zero_lem_1390 ?_
      rw [SchemesCurvesDataNs.schemes_curves_le_lem_390]
      exact hi
    have h_step_hyp_27034 : ∀ i : ℕ,
        (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430.proj i = (s.schemesCurvesDef_40 t hinv).proj i := by
      intro i
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3462]
      exact (SchemesCurvesNs430.abs_eq_lem_860 (s.schemesCurvesDef_40 t hinv).toSchemesCurvesNs430 i).symm
    have key : ∀ i : ℕ, s.toSchemesCurvesNs430.length ≤ i →
        i < s.toSchemesCurvesNs430.length + t.toSchemesCurvesNs430.length →
        ∀ z : ↥((s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430).obj i),
          z ∈ ((s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toSchemesCurvesNs430.schemesCurvesDef_40 t.toSchemesCurvesNs430).proj i).base z := by
      rw [← h_step_hyp_11108]
      intro i matrix_linear_eq_zero_lem_1390 hi z hz y
      rw [h_step_hyp_27034 i]
      exact h_deriv_hyp_28 i matrix_linear_eq_zero_lem_1390 hi z hz y
    rw [heq, hseq]
    exact SchemesCurvesNs654.schemes_curves_nonempty_of_supp_scheme_lem g s'.toSchemesCurvesNs430 s.toSchemesCurvesNs430
      t.toSchemesCurvesNs430 c key

theorem schemes_curves_prop_lem_736 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hcont : IsSchemesCurvesPropPred76 T s) (hcont' : IsSchemesCurvesPropPred76 T' s')
    (h_step_hyp_12574 : schemesCurvesDef_534 T' s' = schemesCurvesDef_534 T s)
    (h_step_hyp_1004 : ∀ (h : (idealDef_128 T s (idealDef_228 T s) (schemesCurvesDef_534 T s)).dim ≤ T.dim)
      (h' : (idealDef_128 T' s' ((idealDef_228 T s).comap c.schemesCurvesDef_12)
        (schemesCurvesDef_534 T s)).dim ≤ T'.dim),
      idealDef_44 s (idealDef_228 T s) (schemesCurvesDef_534 T s)
          (IsSchemesCurvesLePred30 T A (idealDef_128 T s (idealDef_228 T s) (schemesCurvesDef_534 T s)) h) = none ↔
        idealDef_44 s' ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s)
          (IsSchemesCurvesLePred30 T' A
            (idealDef_128 T' s' ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s)) h')
          = none) :
    Nonempty (SchemesCurvesNs654 g
      (schemesCurvesDef_774 hinv T' (IsSchemesCurvesLePred30 T' A) s').schemesCurvesDef_138.toSchemesCurvesNs174
      (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  have hNM : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  have matrix_eq_zero_lem_168 : (idealDef_128 T s (idealDef_228 T s) (schemesCurvesDef_534 T s)).CoreArithmeticModelNs :=
    schemes_curves_prop_lem_886 hG hT s hcont
  have hJ' : (idealDef_128 T' s' (idealDef_228 T' s') (schemesCurvesDef_534 T' s')).CoreArithmeticModelNs :=
    schemes_curves_prop_lem_886 hG hT' s' hcont'
  rw [hNM, h_step_hyp_12574] at hJ'
  have h_step_hyp_30152 : ∀ x : ↥(s.obj s.length),
      idealIdealDef_62 (idealDef_228 T s) x ≤ ((schemesCurvesDef_534 T s : ℕ) : ℕ∞) :=
    fun x => schemes_curves_le_lem_214 hG hT s x
  have key := schemes_curves_prop_lem_268 hG hinv n A B hspec T T' g hT hT' hdim h_le_hyp_68
    h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 (idealDef_228 T s) (schemesCurvesDef_534 T s)
    matrix_eq_zero_lem_168 hJ' h_step_hyp_30152 h_step_hyp_1004
  have hL : schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s
      = idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s) := rfl
  have hU : schemesCurvesDef_774 hinv T' (IsSchemesCurvesLePred30 T' A) s'
      = idealDef_188 hinv T' (IsSchemesCurvesLePred30 T' A) s' (idealDef_228 T' s') (schemesCurvesDef_534 T' s') := rfl
  rw [hNM, h_step_hyp_12574] at hU
  rw [hL, hU]
  exact key

private theorem schemes_curves_eq_of_ideal_lem_258 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    idealDef_188 hinv T rc s J μ = idealDef_188 hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem schemes_curves_prop_of_ideal_lem_246 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (idealDef_128 T s J μ).CoreArithmeticModelNs) : (idealDef_128 T s K ν).CoreArithmeticModelNs := by
  subst hJK
  subst hμν
  exact h

theorem schemes_curves_prop_lem_960 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hcont : IsSchemesCurvesPropPred40 T s) (hcont' : IsSchemesCurvesPropPred40 T' s')
    (h_step_hyp_12574 : schemesCurvesDef_656 T' s' = schemesCurvesDef_656 T s)
    (h_step_hyp_1004 : ∀ (h : (idealDef_128 T s (idealDef_144 T s)
        (T.mult * schemesCurvesDef_656 T s)).dim ≤ T.dim)
      (h' : (idealDef_128 T' s' ((idealDef_144 T s).comap c.schemesCurvesDef_12)
        (T.mult * schemesCurvesDef_656 T s)).dim ≤ T'.dim),
      idealDef_44 s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
          (IsSchemesCurvesLePred30 T A
            (idealDef_128 T s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) h) = none ↔
        idealDef_44 s' ((idealDef_144 T s).comap c.schemesCurvesDef_12) (T.mult * schemesCurvesDef_656 T s)
          (IsSchemesCurvesLePred30 T' A
            (idealDef_128 T' s' ((idealDef_144 T s).comap c.schemesCurvesDef_12)
              (T.mult * schemesCurvesDef_656 T s)) h') = none) :
    Nonempty (SchemesCurvesNs654 g
      (schemesCurvesDef_204 hinv T' (IsSchemesCurvesLePred30 T' A) s').schemesCurvesDef_138.toSchemesCurvesNs174
      (schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  have h_step_hyp_23678 : idealDef_144 T' s' = (idealDef_144 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1040 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 h_step_hyp_12574
  have h_eq_hyp_9392 : T'.mult * schemesCurvesDef_656 T' s' = T.mult * schemesCurvesDef_656 T s := by
    rw [h_step_hyp_12574, h_step_hyp_6248]
  have matrix_eq_zero_lem_168 : (idealDef_128 T s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)).CoreArithmeticModelNs :=
    schemes_curves_prop_lem_1612 hG hT s hcont
  have h_ne_zero_hyp_1926 : (idealDef_128 T' s' (idealDef_144 T' s') (T'.mult * schemesCurvesDef_656 T' s')).CoreArithmeticModelNs :=
    schemes_curves_prop_lem_1612 hG hT' s' hcont'
  have hJ' : (idealDef_128 T' s' ((idealDef_144 T s).comap c.schemesCurvesDef_12)
      (T.mult * schemesCurvesDef_656 T s)).CoreArithmeticModelNs :=
    schemes_curves_prop_of_ideal_lem_246 T' s' (idealDef_144 T' s')
      ((idealDef_144 T s).comap c.schemesCurvesDef_12) (T'.mult * schemesCurvesDef_656 T' s')
      (T.mult * schemesCurvesDef_656 T s) h_step_hyp_23678 h_eq_hyp_9392 h_ne_zero_hyp_1926
  have h_step_hyp_30152 := schemes_curves_le_lem_336 hG hT s hcont
  have hA : schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s
      = idealDef_188 hinv T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s) := rfl
  have hB0 : schemesCurvesDef_204 hinv T' (IsSchemesCurvesLePred30 T' A) s'
      = idealDef_188 hinv T' (IsSchemesCurvesLePred30 T' A) s' (idealDef_144 T' s')
        (T'.mult * schemesCurvesDef_656 T' s') := rfl
  have hB : schemesCurvesDef_204 hinv T' (IsSchemesCurvesLePred30 T' A) s'
      = idealDef_188 hinv T' (IsSchemesCurvesLePred30 T' A) s' ((idealDef_144 T s).comap c.schemesCurvesDef_12)
        (T.mult * schemesCurvesDef_656 T s) :=
    hB0.trans
      (schemes_curves_eq_of_ideal_lem_258 hinv T' (IsSchemesCurvesLePred30 T' A) s' (idealDef_144 T' s')
        ((idealDef_144 T s).comap c.schemesCurvesDef_12) (T'.mult * schemesCurvesDef_656 T' s')
        (T.mult * schemesCurvesDef_656 T s) h_step_hyp_23678 h_eq_hyp_9392)
  rw [hA, hB]
  exact schemes_curves_prop_lem_268 hG hinv n A B hspec T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248
    h_ideal_norm_ideal_le_hyp_10 h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038 (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
    matrix_eq_zero_lem_168 hJ' h_step_hyp_30152 h_step_hyp_1004

theorem schemes_curves_prop_lem_1674 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) (n : ℕ) (A : SchemesCurvesNs54.{u})
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hlt : schemesCurvesDef_534 T' s' < schemesCurvesDef_534 T s) :
    IsIdealAbsIdealIffPred2 ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s) = ∅ := by
  have hNM : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (schemes_curves_iff_of_ideal_lem_38 ((idealDef_228 T s).comap c.schemesCurvesDef_12) (schemesCurvesDef_534 T s) y).1 hy
  rw [← hNM] at hy'
  have hle : idealIdealDef_62 (idealDef_228 T' s') y ≤ ((schemesCurvesDef_534 T' s' : ℕ) : ℕ∞) :=
    schemes_curves_le_lem_214 hG hT' s' y
  have hcast : ((schemesCurvesDef_534 T s : ℕ) : ℕ∞) ≤ ((schemesCurvesDef_534 T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have log_height_abs_le_lem : schemesCurvesDef_534 T s ≤ schemesCurvesDef_534 T' s' := by exact_mod_cast hcast
  exact absurd log_height_abs_le_lem (not_le.mpr hlt)

private theorem schemes_curves_le_lem_202 (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem schemes_curves_prop_lem_938 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) (n : ℕ) (A : SchemesCurvesNs54.{u})
    (T T' : SchemesCurvesNs932.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.CoreArithmeticModelNs) (hT' : T'.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (h_le_hyp_68 : T'.dim ≤ n)
    (h_step_hyp_6248 : T'.mult = T.mult) (h_ideal_norm_ideal_le_hyp_10 : T'.ideal = T.ideal.comap g)
    (h_step_hyp_21574 : SchemesCurvesNs932.SchemesCurvesNs256 T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : SchemeStruct62 hinv A n T g T'.base T'.schemesCurvesDef_52)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (s' : SchemesCurvesDataNs T'.schemesCurvesDef_52 T'.ideal T'.mult T'.boundary)
    (c : SchemesCurvesNs654 g s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (h_step_hyp_60800 : s'.ideal s'.length = (s.ideal s.length).comap c.schemesCurvesDef_12)
    (h_step_hyp_56038 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.schemesCurvesDef_12))
    (hlt : schemesCurvesDef_656 T' s' < schemesCurvesDef_656 T s) :
    IsIdealAbsIdealIffPred2 ((idealDef_144 T s).comap c.schemesCurvesDef_12) (T.mult * schemesCurvesDef_656 T s) = ∅ := by
  have ideal_iff_lem_88 := hG.val_fld_4510
  have h_eq_hyp_8090 := SchemesCurvesNs584.schemes_curves_prop_lem_990 ideal_iff_lem_88 T' hT' s'
  have hchar : CharZero T'.base := h_eq_hyp_8090.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.schemesCurvesDef_52) := h_eq_hyp_8090.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ schemesCurvesDef_656 T s := by omega
  have hNM : idealDef_228 T' s' = (idealDef_228 T s).comap c.schemesCurvesDef_12 :=
    schemes_curves_prop_lem_1410 hG hinv n A T T' g hT hT' hdim h_le_hyp_68 h_step_hyp_6248 h_ideal_norm_ideal_le_hyp_10
      h_step_hyp_21574 hbc s s' c h_step_hyp_60800 h_step_hyp_56038
  have h_step_hyp_50318 : (idealDef_144 T s).comap c.schemesCurvesDef_12
      = idealDef_228 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ schemesCurvesDef_656 T s := by
    unfold idealDef_144
    rw [hNM, h_step_hyp_60800]
    exact schemes_curves_eq_of_ideal_scheme_lem_72 c.schemesCurvesDef_12 (idealDef_228 T s) (s.ideal s.length) T.mult
      (schemesCurvesDef_656 T s)
  rw [h_step_hyp_50318]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * schemesCurvesDef_656 T s : ℕ) : ℕ∞)
      ≤ idealIdealDef_62 (idealDef_228 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ schemesCurvesDef_656 T s) x :=
    (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx
  have hsup : idealIdealDef_62 (idealDef_228 T' s' ^ T.mult ⊔ s'.ideal s'.length ^ schemesCurvesDef_656 T s) x
      = min (idealIdealDef_62 (idealDef_228 T' s' ^ T.mult) x)
        (idealIdealDef_62 (s'.ideal s'.length ^ schemesCurvesDef_656 T s) x) :=
    schemes_curves_eq_of_ideal_lem_458 _ _ x
  have artin_galois_exists_of_submodule_matrix_lem := le_trans hx0 (le_of_eq hsup)
  have h_step_hyp_16150 : ((T.mult * schemesCurvesDef_656 T s : ℕ) : ℕ∞)
      ≤ idealIdealDef_62 (idealDef_228 T' s' ^ T.mult) x := le_trans artin_galois_exists_of_submodule_matrix_lem (min_le_left _ _)
  have hxI : ((T.mult * schemesCurvesDef_656 T s : ℕ) : ℕ∞)
      ≤ idealIdealDef_62 (s'.ideal s'.length ^ schemesCurvesDef_656 T s) x := le_trans artin_galois_exists_of_submodule_matrix_lem (min_le_right _ _)
  have h_le_hyp_14696 : idealIdealDef_62 (s'.ideal s'.length ^ schemesCurvesDef_656 T s) x
      = ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) * idealIdealDef_62 (s'.ideal s'.length) x :=
    schemes_curves_eq_of_ideal_scheme_lem_968 T'.base (s'.proj s'.length ≫ T'.schemesCurvesDef_52) (s'.ideal s'.length)
      (schemesCurvesDef_656 T s) x
  have h_exists_hyp_346 : idealIdealDef_62 (idealDef_228 T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * idealIdealDef_62 (idealDef_228 T' s') x :=
    schemes_curves_eq_of_ideal_scheme_lem_968 T'.base (s'.proj s'.length ≫ T'.schemesCurvesDef_52) (idealDef_228 T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ idealIdealDef_62 (s'.ideal s'.length) x :=
    schemes_curves_le_lem_202 T.mult (schemesCurvesDef_656 T s) hp1 (idealIdealDef_62 (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq h_le_hyp_14696))
  have h_eq_hyp_5264 : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [h_step_hyp_6248]
  have hmem : x ∈ IsIdealAbsIdealIffPred2 (s'.ideal s'.length) T'.mult :=
    (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (h_eq_hyp_5264.trans_le hA)
  have hb := schemes_curves_le_lem_422 hG hT' s' x hmem
  have h_step_hyp_17942 : ((T.mult * schemesCurvesDef_656 T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * idealIdealDef_62 (idealDef_228 T' s') x :=
    le_trans h_step_hyp_16150 (le_of_eq h_exists_hyp_346)
  have h_step_hyp_61764 : ((schemesCurvesDef_656 T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * idealIdealDef_62 (idealDef_228 T' s') x := by
    rw [Nat.mul_comm (schemesCurvesDef_656 T s) T.mult]
    exact h_step_hyp_17942
  have hC : ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) ≤ idealIdealDef_62 (idealDef_228 T' s') x :=
    schemes_curves_le_lem_202 (schemesCurvesDef_656 T s) T.mult hm1 (idealIdealDef_62 (idealDef_228 T' s') x) h_step_hyp_61764
  have hfin : ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) ≤ ((schemesCurvesDef_656 T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have log_height_abs_le_lem : schemesCurvesDef_656 T s ≤ schemesCurvesDef_656 T' s' := by exact_mod_cast hfin
  omega

end SchemesCurvesNs936

end
