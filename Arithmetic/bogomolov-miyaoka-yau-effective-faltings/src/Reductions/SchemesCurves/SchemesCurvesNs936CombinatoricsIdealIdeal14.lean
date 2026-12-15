import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section Combinatorics

variable {Y : Scheme.{u}}

def idealIdealDef_14 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem schemes_curves_mem_of_ideal_lem_32 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    idealIdealDef_14 L J = ⨆ j ∈ J, L.get j := rfl

def mvpoly_poly_ideal_eq_lem_2 (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((idealIdealDef_14 L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((idealIdealDef_14 L J).support : Set ↥Y) → C' = C}

open Classical in
def idealIrredIdealDef_2 (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then idealIdealDef_62 I h.genericPoint else 0

def IsIdealPropPred14 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ mvpoly_poly_ideal_eq_lem_2 L J ∧ (m : ℕ∞) ≤ idealIrredIdealDef_2 I C

def IsIdealAbsIdealExistsPred12 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), IsIdealPropPred14 I m L r J C}

def wittSubspaceDef_336 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) J C), idealIrredIdealDef_2 I C

def IsCoprimeLePred18 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) J C ∧ idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L

def idealSumDef_4 {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def IsIdealAbsIdealExistsPred8 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧ idealSumDef_4 J = c}

open Classical in
def idealDef_152 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), IsCoprimeLePred18 I m L J ∧ idealSumDef_4 J = IsIdealAbsIdealExistsPred8 I m L then
    h.choose
  else ∅

def idealAbsSchemeDef_6 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    IsIdealPropPred14 I m L (IsIdealAbsIdealExistsPred12 I m L) (idealDef_152 I m L) C ∧ idealIrredIdealDef_2 I C = wittSubspaceDef_336 I m L}

def idealSchemeSchemeDef_2 {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def idealSchemeIdealDef_12 (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : IsIdealAbsIdealExistsPred12 I m L ≠ 0 ∧
      IsOpen (⇑(idealIdealDef_14 L (idealDef_152 I m L)).subschemeι.base ⁻¹' idealAbsSchemeDef_6 I m L) then
    idealSchemeSchemeDef_2 (idealIdealDef_14 L (idealDef_152 I m L)).subschemeι
      (⇑(idealIdealDef_14 L (idealDef_152 I m L)).subschemeι.base ⁻¹' idealAbsSchemeDef_6 I m L) h.2
  else ⊤

end Combinatorics

namespace SchemesCurvesDataNs

section h_step_hyp_3224

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def idealDef_252 (d : SchemesCurvesDataNs p I m E) : (d.obj d.length).IdealSheafData :=
  idealSchemeIdealDef_12 (d.ideal d.length) m (d.boundary d.length)

def IsIdealSuppExistsPred (d : SchemesCurvesDataNs p I m E) : Prop :=
  idealDef_252 d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((idealDef_252 d).subschemeι ≫ d.proj d.length ≫ p) ∧
  SchemesCurvesBaseNs2 (d.proj d.length ≫ p) (idealDef_252 d) (d.boundary d.length) ∧
  (((idealDef_252 d).support : Set ↥(d.obj d.length)) ⊆ IsIdealAbsIdealIffPred2 (d.ideal d.length) m) ∧
  (∃ B : (SchemesCurvesNs690 (idealDef_252 d)).IdealSheafData,
    ((idealDef_252 d).comap (SchemesCurvesNs690.proj (idealDef_252 d))) ^ m * B =
      (d.ideal d.length).comap (SchemesCurvesNs690.proj (idealDef_252 d)))

open Classical in
def schemesCurvesDef_224 (hinv : IdealSchemeStruct56.{u}) (d : SchemesCurvesDataNs p I m E) :
    SchemesCurvesDataNs p I m E :=
  if h : IsIdealSuppExistsPred d then
    d.schemesCurvesDef_40
      (idealSuppDef (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (idealDef_252 d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def absDef_390 (hinv : IdealSchemeStruct56.{u}) (d : SchemesCurvesDataNs p I m E) :
    ℕ → SchemesCurvesDataNs p I m E
  | 0 => d
  | (n + 1) => schemesCurvesDef_224 hinv (absDef_390 hinv d n)

theorem schemes_curves_eq_lem_2918 (hinv : IdealSchemeStruct56.{u}) (d : SchemesCurvesDataNs p I m E) :
    absDef_390 hinv d 0 = d := rfl

theorem schemes_curves_eq_lem_3658 (hinv : IdealSchemeStruct56.{u}) (d : SchemesCurvesDataNs p I m E) (n : ℕ) :
    absDef_390 hinv d (n + 1) = schemesCurvesDef_224 hinv (absDef_390 hinv d n) := rfl

def IsIdealSchemeEqPred4 (hinv : IdealSchemeStruct56.{u}) (d : SchemesCurvesDataNs p I m E) (n : ℕ) : Prop :=
  (absDef_390 hinv d (n + 1)).length = (absDef_390 hinv d n).length

end h_step_hyp_3224

end SchemesCurvesDataNs

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def idealDef_186 (hinv : IdealSchemeStruct56.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : SchemesCurvesDataNs p I m E :=
  SchemesCurvesDataNs.absDef_390 hinv (idealSchemeDef_94 p I m E)
    (sInf {n : ℕ | SchemesCurvesDataNs.IsIdealSchemeEqPred4 hinv (idealSchemeDef_94 p I m E) n})

end Seq

def schemesCurvesDef_546 (hinv : IdealSchemeStruct56.{u}) : SchemesCurvesNs54.{u} :=
  fun T => (idealDef_186 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary).schemesCurvesDef_138

theorem schemes_curves_eq_lem_742 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u}) :
    schemesCurvesDef_546 hinv T =
      (idealDef_186 hinv T.schemesCurvesDef_52 T.ideal T.mult T.boundary).schemesCurvesDef_138 := rfl

end SchemesCurvesNs936

end
