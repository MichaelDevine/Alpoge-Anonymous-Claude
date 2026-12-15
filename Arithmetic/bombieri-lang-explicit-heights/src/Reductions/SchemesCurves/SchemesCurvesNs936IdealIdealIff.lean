import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemesCurvesNs936

variable {X : Scheme.{u}}

def IsIdealIdealIffPred (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, idealIdealDef_62 I x ≤ (m : ℕ∞)

theorem schemes_curves_le_of_ideal_lem_22 (I : X.IdealSheafData) (m : ℕ) :
    IsIdealIdealIffPred I m ↔ ∀ x : X, idealIdealDef_62 I x ≤ (m : ℕ∞) := Iff.rfl

structure IdealStruct26 (I : X.IdealSheafData) (m : ℕ) : Prop where
  schemes_curves_prop_of_ideal_scheme_lem_544 : IsIdealIdealIffPred I m
  val_fld_3588 : (IsIdealAbsIdealIffPred2 I m).Nonempty

def schemesCurvesDef_484 (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem schemes_curves_eq_lem_3168 (m : ℕ) : schemesCurvesDef_484 m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem schemes_curves_eq_lem_2408 : schemesCurvesDef_484 1 = 1 := rfl

def IsSchemesCurvesLePred40 (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * schemesCurvesDef_484 m

theorem schemes_curves_le_lem_258 {m : ℕ} (h : m ≤ 1) : IsSchemesCurvesLePred40 m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * schemesCurvesDef_484 m) = 1
  exact if_pos h

theorem schemes_curves_le_lem_338 {m : ℕ} (h : 2 ≤ m) : IsSchemesCurvesLePred40 m = (m - 1) * schemesCurvesDef_484 m := by
  show (if m ≤ 1 then 1 else (m - 1) * schemesCurvesDef_484 m) = (m - 1) * schemesCurvesDef_484 m
  exact if_neg (by omega)

theorem ideal_scheme_eq_lem_50 : IsSchemesCurvesLePred40 1 = 1 := schemes_curves_le_lem_258 le_rfl

noncomputable def idealIdealSchemeDef_10 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod

theorem sum_le_of_ideal_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    idealIdealSchemeDef_10 k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod := rfl

noncomputable def idealIdealSchemeDef_16 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  idealIdealSchemeDef_10 k p I m (IsSchemesCurvesLePred40 m)

theorem schemes_curves_eq_of_ideal_scheme_lem_424 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : idealIdealSchemeDef_16 k p I m = idealIdealSchemeDef_10 k p I m (IsSchemesCurvesLePred40 m) := rfl

def IdealSchemeStruct8 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, idealIdealSchemeDef_10 k p I m (s + 1) ≤ idealIdealSchemeDef_10 k p I m s

def IdealSchemeStruct32 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s t : ℕ, idealIdealSchemeDef_10 k p I m s * idealIdealSchemeDef_10 k p I m t ≤ idealIdealSchemeDef_10 k p I m (s + t)

def IdealSchemeStruct24 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (s + 1)) = idealIdealSchemeDef_10 k p I m s

def IdealSchemeStruct2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, 1 ≤ s →
      idealAbsDef_28 k p (s - 1) (idealIdealSchemeDef_10 k p I m s) =
        idealAbsDef_28 k p (m - 1) I

def IdealSchemeStruct26 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, 1 ≤ s →
      idealAbsDef_28 k p (s - 1) (idealIdealSchemeDef_10 k p I m s) *
          idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m s) ≤ idealIdealSchemeDef_10 k p I m s

def IdealSchemeStruct40 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ r t : ℕ, (m - 1) * schemesCurvesDef_484 m ≤ t →
      idealIdealSchemeDef_10 k p I m (r * schemesCurvesDef_484 m) * idealIdealSchemeDef_10 k p I m t =
        idealIdealSchemeDef_10 k p I m (r * schemesCurvesDef_484 m + t)

def IdealSchemeStruct28 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      idealIdealSchemeDef_10 k p I m (r * schemesCurvesDef_484 m) ^ j = idealIdealSchemeDef_10 k p I m (j * (r * schemesCurvesDef_484 m))

def IdealSchemeStruct4 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * schemesCurvesDef_484 m →
      idealAbsDef_28 k p i (idealIdealSchemeDef_10 k p I m (r * schemesCurvesDef_484 m)) ^ (r * schemesCurvesDef_484 m) ≤
        idealIdealSchemeDef_10 k p I m (r * schemesCurvesDef_484 m) ^ (r * schemesCurvesDef_484 m - i)

def SchemesCurvesNs236 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, 1 ≤ s →
      IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_10 k p I m s) s = IsIdealAbsIdealIffPred2 I m ∧ IsIdealIdealIffPred (idealIdealSchemeDef_10 k p I m s) s

theorem SchemesCurvesNs236.apply (h : SchemesCurvesNs236.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : IdealStruct26 I m) (s : ℕ) (hs : 1 ≤ s) :
    IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_10 k p I m s) s = IsIdealAbsIdealIffPred2 I m ∧ IsIdealIdealIffPred (idealIdealSchemeDef_10 k p I m s) s :=
  h k X p I m hm hmax s hs

theorem SchemesCurvesNs236.schemes_curves_eq_of_ideal_scheme_lem_724 (h : SchemesCurvesNs236.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : IdealStruct26 I m) (s : ℕ) (hs : 1 ≤ s) :
    IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_10 k p I m s) s = IsIdealAbsIdealIffPred2 I m :=
  (h k X p I m hm hmax s hs).1

theorem SchemesCurvesNs236.schemes_curves_prop_of_ideal_scheme_lem_544 (h : SchemesCurvesNs236.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : IdealStruct26 I m) (s : ℕ) (hs : 1 ≤ s) :
    IsIdealIdealIffPred (idealIdealSchemeDef_10 k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def IdealSchemeStruct30 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ idealIdealSchemeDef_10 k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X),
        (d.SchemesCurvesNs808 p I m E ↔ d.SchemesCurvesNs808 p J (m * s) E) ∧
        (d.SchemesCurvesNs808 p I m E → ∀ i : ℕ, i ≤ d.length →
          IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 J (m * s) i) (m * s) = IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m)

def IdealSchemeStruct12 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → IdealStruct26 I m →
    ∀ (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X),
      (d.SchemesCurvesNs808 p I m E ↔ d.SchemesCurvesNs808 p (idealIdealSchemeDef_16 k p I m) (IsSchemesCurvesLePred40 m) E) ∧
      (d.SchemesCurvesNs808 p I m E → ∀ i : ℕ, i ≤ d.length →
        IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 (idealIdealSchemeDef_16 k p I m) (IsSchemesCurvesLePred40 m) i) (IsSchemesCurvesLePred40 m) =
          IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m) ∧
      (idealAbsDef_28 k p (IsSchemesCurvesLePred40 m - 1) (idealIdealSchemeDef_16 k p I m) *
          idealIdealSchemeDef_22 k p (idealIdealSchemeDef_16 k p I m) ≤ idealIdealSchemeDef_16 k p I m) ∧
      (∀ i : ℕ, i < IsSchemesCurvesLePred40 m →
        idealAbsDef_28 k p i (idealIdealSchemeDef_16 k p I m) ^ IsSchemesCurvesLePred40 m ≤
          idealIdealSchemeDef_16 k p I m ^ (IsSchemesCurvesLePred40 m - i))

structure SchemesCurvesStruct16 : Prop where
  schemes_curves_eq_lem_2784 : IdealSchemeStruct12.{u}
  schemes_curves_eq_lem_402 : IdealSchemeStruct8.{u}
  sum_le_lem_508 : IdealSchemeStruct32.{u}
  schemes_curves_le_lem_320 : IdealSchemeStruct24.{u}
  schemes_curves_eq_lem_2986 : IdealSchemeStruct2.{u}
  schemes_curves_prop_lem_1446 : IdealSchemeStruct26.{u}
  ideal_scheme_eq_lem_58 : IdealSchemeStruct40.{u}
  ideal_scheme_eq_lem_46 : IdealSchemeStruct28.{u}
  ideal_scheme_eq_lem_2 : IdealSchemeStruct4.{u}
  schemes_curves_eq_lem_1250 : SchemesCurvesNs236.{u}
  schemes_curves_eq_lem_3506 : IdealSchemeStruct30.{u}

end SchemesCurvesNs936
