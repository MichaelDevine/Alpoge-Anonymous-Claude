import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

def SchemesCurvesTransportNs2 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure SchemesCurvesStruct238 (T : SchemesCurvesNs932.{u}) : Prop where
  valid : T.CoreArithmeticModelNs
  monomial : SchemesCurvesTransportNs2 T.boundary T.ideal

def IsSchemesCurvesLePred36 {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem schemes_curves_le_lem_322 {n : ℕ} (J : Finset (Fin n)) :
    IsSchemesCurvesLePred36 J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem schemes_curves_iff_lem_236 {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ IsSchemesCurvesLePred36 J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [IsSchemesCurvesLePred36, List.mem_map, Finset.mem_sort]

structure SchemesCurvesNs38 (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def SchemesCurvesNs38.IsSchemesCurvesLePred36 {n : ℕ} (K : SchemesCurvesNs38 n) : List ℕ :=
  _root_.SchemesCurvesNs936.SchemesCurvesNs122.IsSchemesCurvesLePred36 K.positions

def SchemesCurvesNs38.ArtinGaloisFramesNs {n n' : ℕ} (K : SchemesCurvesNs38 n) (K' : SchemesCurvesNs38 n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.IsSchemesCurvesLePred36 K'.IsSchemesCurvesLePred36)))

def SchemesCurvesNs38.Le {n n' : ℕ} (K : SchemesCurvesNs38 n) (K' : SchemesCurvesNs38 n') : Prop :=
  K.ArtinGaloisFramesNs K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.IsSchemesCurvesLePred36 = K'.IsSchemesCurvesLePred36)

def SchemesCurvesNs38.extend_2 {n : ℕ} (K : SchemesCurvesNs38 n) : SchemesCurvesNs38 (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def sum_eq_lem_20 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    SchemesCurvesNs38 L.length where
  positions := idealDef_152 I m L
  rank := IsIdealAbsIdealExistsPred12 I m L
  value := wittSubspaceDef_336 I m L

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_480 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (sum_eq_lem_20 I m L).positions = idealDef_152 I m L := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_114 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (sum_eq_lem_20 I m L).rank = IsIdealAbsIdealExistsPred12 I m L := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_956 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (sum_eq_lem_20 I m L).value = wittSubspaceDef_336 I m L := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_274 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (sum_eq_lem_20 I m L).IsSchemesCurvesLePred36 = IsSchemesCurvesLePred36 (idealDef_152 I m L) := rfl

def IsSchemeEqZeroPred2 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesStruct238 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      SchemesCurvesStruct238 (T.schemeDef_36 Y q h) →
      ((IsIdealAbsIdealExistsPred12 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (sum_eq_lem_20 T.ideal T.mult T.boundary).Le
            (sum_eq_lem_20 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((sum_eq_lem_20 T.ideal T.mult T.boundary).rank =
              (sum_eq_lem_20 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (sum_eq_lem_20 T.ideal T.mult T.boundary).value =
              (sum_eq_lem_20 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (sum_eq_lem_20 T.ideal T.mult T.boundary).IsSchemesCurvesLePred36 =
              (sum_eq_lem_20 (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).IsSchemesCurvesLePred36) →
          idealSchemeIdealDef_12 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap h) ∧
        ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap h = ⊤ →
          (sum_eq_lem_20 T.ideal T.mult T.boundary).ArtinGaloisFramesNs
              (sum_eq_lem_20 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            IsIdealAbsIdealExistsPred12 (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def IsCardIffPred2 : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (IsSchemesCurvesLePred36 J) (IsSchemesCurvesLePred36 J') ↔
        List.Lex (· < ·) (IsSchemesCurvesLePred36 (J.image f)) (IsSchemesCurvesLePred36 (J'.image f)))

end SchemesCurvesNs122

end SchemesCurvesNs936

end
