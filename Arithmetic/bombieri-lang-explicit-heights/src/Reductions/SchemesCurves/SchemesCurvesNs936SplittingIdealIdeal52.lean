import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace SchemesCurvesNs936

section Splitting

variable {X : Scheme.{u}}

def idealIdealDef_52 (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, SchemesCurvesNs874 E I q.1 q.2 then
    h.choose
  else (⊤, I)

def idealIdealDef_36 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (idealIdealDef_52 E I).1

def IsIdealIdealExistsPred6 (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (idealIdealDef_52 E I).2

theorem schemes_curves_prop_of_ideal_lem_60 (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, SchemesCurvesNs874 E I q.1 q.2) :
    SchemesCurvesNs874 E I (idealIdealDef_36 E I) (IsIdealIdealExistsPred6 E I) := by
  unfold idealIdealDef_36 IsIdealIdealExistsPred6 idealIdealDef_52
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section h_step_hyp_51688

variable {X : Scheme.{u}}

def IsIdealAbsIdealExistsPred4 (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ idealIdealDef_62 N x}

def IsIdealAbsSchemeExistsPred (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ idealIdealDef_62 N x}

end h_step_hyp_51688

section h_step_hyp_34852

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def idealDef_44 (s : SchemesCurvesDataNs p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : SchemesCurvesNs590 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).SchemesCurvesNs808 (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).idealSchemeDef_92 (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def idealDef_28 (hinv : IdealSchemeStruct56.{u}) (s : SchemesCurvesDataNs p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : SchemesCurvesNs590 (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    SchemesCurvesDataNs p I m E :=
  match idealDef_44 s J μ t with
  | some d => s.schemesCurvesDef_40 d hinv
  | none => s

end h_step_hyp_34852

section h_step_hyp_3224

def idealDef_128 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  schemesCurvesDef_52 := s.proj s.length ≫ T.schemesCurvesDef_52
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def idealDef_188 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  if h : (idealDef_128 T s J μ).dim ≤ T.dim then
    idealDef_28 hinv s J μ (rc (idealDef_128 T s J μ) h)
  else s

def IsAbsLePred172 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) :
    ℕ → SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  | 0 => idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 ((IsAbsLePred172 hinv T rc n).boundary
            (IsAbsLePred172 hinv T rc n).length)
            ((IsAbsLePred172 hinv T rc n).ideal (IsAbsLePred172 hinv T rc n).length)) ∧
        (IsIdealAbsIdealIffPred2
            (IsIdealIdealExistsPred6 ((IsAbsLePred172 hinv T rc n).boundary
              (IsAbsLePred172 hinv T rc n).length)
              ((IsAbsLePred172 hinv T rc n).ideal (IsAbsLePred172 hinv T rc n).length))
            (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 ((IsAbsLePred172 hinv T rc n).boundary
              (IsAbsLePred172 hinv T rc n).length)
              ((IsAbsLePred172 hinv T rc n).ideal
                (IsAbsLePred172 hinv T rc n).length)))).Nonempty then
      idealDef_188 hinv T rc (IsAbsLePred172 hinv T rc n)
        (IsIdealIdealExistsPred6 ((IsAbsLePred172 hinv T rc n).boundary
          (IsAbsLePred172 hinv T rc n).length)
          ((IsAbsLePred172 hinv T rc n).ideal (IsAbsLePred172 hinv T rc n).length))
        (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 ((IsAbsLePred172 hinv T rc n).boundary
          (IsAbsLePred172 hinv T rc n).length)
          ((IsAbsLePred172 hinv T rc n).ideal (IsAbsLePred172 hinv T rc n).length)))
    else IsAbsLePred172 hinv T rc n

def schemesCurvesDef_298 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  IsAbsLePred172 hinv T rc (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1)

def IsAbsLePred198 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ℕ → SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        IsIdealAbsSchemeExistsPred
          (IsIdealIdealExistsPred6 ((IsAbsLePred198 hinv T rc s₀ n).boundary
            (IsAbsLePred198 hinv T rc s₀ n).length)
            ((IsAbsLePred198 hinv T rc s₀ n).ideal (IsAbsLePred198 hinv T rc s₀ n).length))
          (IsIdealAbsIdealIffPred2 ((IsAbsLePred198 hinv T rc s₀ n).ideal
            (IsAbsLePred198 hinv T rc s₀ n).length) T.mult) then
      idealDef_188 hinv T rc (IsAbsLePred198 hinv T rc s₀ n)
        (IsIdealIdealExistsPred6 ((IsAbsLePred198 hinv T rc s₀ n).boundary
            (IsAbsLePred198 hinv T rc s₀ n).length)
            ((IsAbsLePred198 hinv T rc s₀ n).ideal (IsAbsLePred198 hinv T rc s₀ n).length) ^ T.mult ⊔
          (IsAbsLePred198 hinv T rc s₀ n).ideal (IsAbsLePred198 hinv T rc s₀ n).length ^
            IsIdealAbsSchemeExistsPred
              (IsIdealIdealExistsPred6 ((IsAbsLePred198 hinv T rc s₀ n).boundary
                (IsAbsLePred198 hinv T rc s₀ n).length)
                ((IsAbsLePred198 hinv T rc s₀ n).ideal (IsAbsLePred198 hinv T rc s₀ n).length))
              (IsIdealAbsIdealIffPred2 ((IsAbsLePred198 hinv T rc s₀ n).ideal
                (IsAbsLePred198 hinv T rc s₀ n).length) T.mult))
        (T.mult *
          IsIdealAbsSchemeExistsPred
            (IsIdealIdealExistsPred6 ((IsAbsLePred198 hinv T rc s₀ n).boundary
              (IsAbsLePred198 hinv T rc s₀ n).length)
              ((IsAbsLePred198 hinv T rc s₀ n).ideal (IsAbsLePred198 hinv T rc s₀ n).length))
            (IsIdealAbsIdealIffPred2 ((IsAbsLePred198 hinv T rc s₀ n).ideal
              (IsAbsLePred198 hinv T rc s₀ n).length) T.mult))
    else IsAbsLePred198 hinv T rc s₀ n

def schemesCurvesDef_706 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  IsAbsLePred198 hinv T rc (schemesCurvesDef_298 hinv T rc)
    (IsIdealAbsSchemeExistsPred
      (IsIdealIdealExistsPred6 ((schemesCurvesDef_298 hinv T rc).boundary (schemesCurvesDef_298 hinv T rc).length)
        ((schemesCurvesDef_298 hinv T rc).ideal (schemesCurvesDef_298 hinv T rc).length))
      (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_298 hinv T rc).ideal (schemesCurvesDef_298 hinv T rc).length) T.mult) + 1)

def schemesCurvesDef_438 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) :
    SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary :=
  (schemesCurvesDef_706 hinv T rc).schemesCurvesDef_40
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (schemesCurvesDef_546 hinv
        (idealDef_128 T (schemesCurvesDef_706 hinv T rc)
          ((schemesCurvesDef_706 hinv T rc).ideal (schemesCurvesDef_706 hinv T rc).length) T.mult)))
    hinv

def schemesCurvesDef_516 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : ∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) : T.ArtinGaloisNs56 :=
  if IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ then
    idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  else
    (schemesCurvesDef_438 hinv T rc).schemesCurvesDef_138

end h_step_hyp_3224

end SchemesCurvesNs936

end
