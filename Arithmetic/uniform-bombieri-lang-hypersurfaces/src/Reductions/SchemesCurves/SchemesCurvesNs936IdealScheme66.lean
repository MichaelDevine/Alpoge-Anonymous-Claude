import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs346

def idealSchemeDef_66 (T : SchemesCurvesNs932.{u}) : T.ArtinGaloisNs56 :=
  (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).schemesCurvesDef_138

def IsIdealSchemePropPred16 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) : Prop :=
  c.mvpolyPolyIdealDef_54 {j} ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p I m) U

structure SchemesCurvesNs352 (T : SchemesCurvesNs932.{u}) : Type (u + 1) where
  idx : Type u
  val_fld_5396 : Finite idx
  val_fld_1310 : idx → T.scheme.Opens
  polyIdealDef : (i : idx) → (val_fld_1310 i).toScheme.IdealSheafData

instance h_step_hyp_45936 {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) : Finite D.idx :=
  D.val_fld_5396

structure IdealStruct76 (T : SchemesCurvesNs932.{u}) (D : SchemesCurvesNs352 T)
    (hft : LocallyOfFiniteType T.schemesCurvesDef_52) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.val_fld_1310 = ⊤
  prop_fld_2292 : ∀ i : D.idx, IsAffineOpen (D.val_fld_1310 i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (IsIdealAbsIdealIffPred2 W μ) ((D.val_fld_1310 i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.polyIdealDef i = ⊤) ∨
    (∃ (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) (j : Fin n),
      D.polyIdealDef i = c.mvpolyPolyIdealDef_54 {j} ∧
        @IsIdealSchemePropPred16 T.base _ T.scheme T.schemesCurvesDef_52 hft W μ (D.val_fld_1310 i) n c j)

def schemesCurvesDef_442 (T : SchemesCurvesNs932.{u}) : SchemesCurvesNs352 T where
  idx := PUnit.{u + 1}
  val_fld_5396 := inferInstance
  val_fld_1310 := fun _ => ⊤
  polyIdealDef := fun _ => ⊤

def idealDef_78 (T : SchemesCurvesNs932.{u}) (hft : LocallyOfFiniteType T.schemesCurvesDef_52)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : SchemesCurvesNs352 T :=
  if h : ∃ D : SchemesCurvesNs352 T, IdealStruct76 T D hft W μ then h.choose else schemesCurvesDef_442 T

def SchemesCurvesNs352.matrix_linear_eq_lem_60 {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) : Scheme.{u} :=
  schemeSchemeDef_48 T.scheme D.val_fld_1310

def SchemesCurvesNs352.schemeDef_122 {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) : D.matrix_linear_eq_lem_60 ⟶ T.scheme :=
  schemeDef_148 T.scheme D.val_fld_1310

def SchemesCurvesNs352.ι {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) (i : D.idx) :
    (D.val_fld_1310 i).toScheme ⟶ D.matrix_linear_eq_lem_60 :=
  Sigma.ι (fun i => (D.val_fld_1310 i).toScheme) i

def SchemesCurvesNs352.idealDef_22 {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) : D.matrix_linear_eq_lem_60.IdealSheafData :=
  ⨅ i : D.idx, idealSchemeIdealDef_14 (D.ι i) (D.polyIdealDef i)

def SchemesCurvesNs352.idealDef {T : SchemesCurvesNs932.{u}} (D : SchemesCurvesNs352 T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := D.matrix_linear_eq_lem_60
  schemesCurvesDef_52 := D.schemeDef_122 ≫ T.schemesCurvesDef_52
  ideal := W.comap D.schemeDef_122
  mult := μ
  boundary := T.boundary.map (fun CoreArithmeticNs1746 => CoreArithmeticNs1746.comap D.schemeDef_122)

section IsPrimeZmodLePred8

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def idealAbsDef_30 (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => idealIdealSchemeDef_4 (s.map i) (s.center i) (idealAbsDef_30 s H i)

theorem schemes_curves_eq_of_ideal_lem_490 (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) :
    idealAbsDef_30 s H 0 = H.comap s.isoZero.hom := rfl

theorem schemes_curves_eq_of_ideal_lem_266 (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) (i : ℕ) :
    idealAbsDef_30 s H (i + 1) =
      idealIdealSchemeDef_4 (s.map i) (s.center i) (idealAbsDef_30 s H i) := rfl

def idealIdealDef_58 (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  idealAbsDef_30 s H s.length

theorem schemes_curves_eq_of_ideal_lem_104 (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) :
    idealIdealDef_58 s H = idealAbsDef_30 s H s.length := rfl

def schemesCurvesDef_710 (s : SchemesCurvesDataNs p I m E) (d : SchemesCurvesNs430 (s.obj s.length)) :
    Option (SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.idealSchemeDef_92 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def schemesCurvesDef_58 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (d : SchemesCurvesNs430 (s.obj s.length)) : SchemesCurvesDataNs p I m E :=
  match schemesCurvesDef_710 s d with
  | some t => s.schemesCurvesDef_40 t hinv
  | none => s

end IsPrimeZmodLePred8

def idealDef_194 (S : SchemesCurvesNs932.{u}) (hft : LocallyOfFiniteType S.schemesCurvesDef_52) :
    S.scheme.IdealSheafData :=
  @idealIdealSchemeDef_16 S.base _ _ S.scheme S.schemesCurvesDef_52 hft S.ideal S.mult

def idealDef_94 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : SchemesCurvesNs932.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  schemesCurvesDef_52 := s.proj s.length ≫ S.schemesCurvesDef_52
  ideal :=
    @idealIdealSchemeDef_16 S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.schemesCurvesDef_52) hft
      (s.ideal s.length) S.mult
  mult := IsSchemesCurvesLePred40 S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def idealDef_188 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56)
    (S : SchemesCurvesNs932.{u}) (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_step_hyp_32892 : ℕ) :
    SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) then
    if hdim : (idealDef_94 S s hft extra keep).dim ≤ T.dim then
      schemesCurvesDef_58 hinv s
        (SchemesCurvesNs430.schemesCurvesDef_538 (rc (idealDef_94 S s hft extra keep) hdim h_step_hyp_32892).toSchemesCurvesNs174)
    else s
  else s

def idealAbsDef_2 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u}) :
    ℕ → SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary
  | 0 => idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary
  | j + 1 => idealDef_188 hinv T rc S (idealAbsDef_2 hinv T rc S j) [] 0 j

def idealDef_50 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (S : SchemesCurvesNs932.{u})
    (H : S.scheme.IdealSheafData) : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary :=
  idealDef_188 hinv T rc S (idealAbsDef_2 hinv T rc S S.boundary.length)
    [idealIdealDef_58 (idealAbsDef_2 hinv T rc S S.boundary.length) H] S.boundary.length 0

def core_arithmetic_prop_lem_28 (T S : SchemesCurvesNs932.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) :
    Option (SchemesCurvesNs430 T.scheme) :=
  if h : ∃ d : SchemesCurvesNs430 T.scheme,
      SchemesCurvesNs138 φ s.toSchemesCurvesNs430.schemesCurvesDef_28 d.schemesCurvesDef_28 then
    some h.choose
  else
    none

def schemesCurvesDef_754 (T : SchemesCurvesNs932.{u}) (d : SchemesCurvesNs430 T.scheme) : T.ArtinGaloisNs56 :=
  if h : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary then
    (d.idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary h).schemesCurvesDef_138
  else
    idealSchemeDef_66 T

def schemesCurvesDef_4 (T : SchemesCurvesNs932.{u}) : SchemesCurvesNs932.{u} :=
  T.idealDef_138 (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem schemes_curves_ne_lem_4 (T : SchemesCurvesNs932.{u}) :
    schemesCurvesDef_4 T = T.idealDef_138 (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem schemes_curves_eq_lem_2996 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).base = T.base := rfl

@[simp] theorem schemes_curves_eq_lem_3366 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).scheme = T.scheme := rfl

@[simp] theorem schemes_curves_eq_lem_1026 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).schemesCurvesDef_52 = T.schemesCurvesDef_52 := rfl

@[simp] theorem schemes_curves_eq_lem_2990 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).ideal = T.ideal := rfl

@[simp] theorem schemes_curves_eq_lem_896 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).mult = T.mult := rfl

@[simp] theorem schemes_curves_ne_lem_22 (T : SchemesCurvesNs932.{u}) : (schemesCurvesDef_4 T).dim = T.dim := rfl

theorem schemes_curves_ne_lem_8 (T : SchemesCurvesNs932.{u}) :
    (schemesCurvesDef_4 T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def schemesCurvesDef_692 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) : T.ArtinGaloisNs56 :=
  have hft : LocallyOfFiniteType (schemesCurvesDef_4 T).schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.val_fld_6262
  let W := idealDef_194 (schemesCurvesDef_4 T) hft
  let μ := IsSchemesCurvesLePred40 (schemesCurvesDef_4 T).mult
  let D := idealDef_78 (schemesCurvesDef_4 T) hft W μ
  let S := D.idealDef W μ
  match core_arithmetic_prop_lem_28 (schemesCurvesDef_4 T) S D.schemeDef_122 (idealDef_50 hinv (schemesCurvesDef_4 T) rc S D.idealDef_22) with
  | some d => schemesCurvesDef_754 T d
  | none => idealSchemeDef_66 T

def IsAbsLePred4 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) : T.ArtinGaloisNs56 :=
  if core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs then
    if IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ then idealSchemeDef_66 T else schemesCurvesDef_692 hinv T rc core_arithmetic_eq_lem_15176
  else
    idealSchemeDef_66 T

theorem schemes_curves_eq_lem_1894 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅) : IsAbsLePred4 hinv T rc = idealSchemeDef_66 T := by
  unfold IsAbsLePred4
  rw [dif_pos core_arithmetic_eq_lem_15176, if_pos h]

def IsSchemesCurvesLePred28 (hinv : IdealSchemeStruct56.{u}) :
    ∀ T : SchemesCurvesNs932.{u}, (∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) → T.ArtinGaloisNs56 :=
  fun T rc => IsAbsLePred4 hinv T rc

end SchemesCurvesNs346

end SchemesCurvesNs936

end
