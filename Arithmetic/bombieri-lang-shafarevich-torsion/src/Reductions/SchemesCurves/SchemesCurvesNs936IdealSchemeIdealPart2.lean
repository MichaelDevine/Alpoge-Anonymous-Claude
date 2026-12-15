import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def idealSchemeIdealDef_14 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) : X.IdealSheafData :=
  (I.subschemeι ≫ σ).ker

theorem schemes_curves_eq_of_ideal_scheme_lem_308 {S X : Scheme.{u}} (f : S ⟶ X) (I : S.IdealSheafData) :
    I.map f = idealSchemeIdealDef_14 f I := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_812 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) (I : W.IdealSheafData) :
    idealSchemeIdealDef_14 (g ≫ w) I = idealSchemeIdealDef_14 w (idealSchemeIdealDef_14 g I) := by
  simp only [← schemes_curves_eq_of_ideal_scheme_lem_308, Scheme.IdealSheafData.map_comp]

theorem schemes_curves_eq_of_ideal_scheme_lem_714 {S X : Scheme.{u}} (σ : S ⟶ X) (I : S.IdealSheafData) :
    idealSchemeIdealDef_14 σ I = (I.subschemeι ≫ σ).ker := rfl

def SchemesCurvesNs174.SchemesCurvesNs26 {X : Scheme.{u}} (B B' : SchemesCurvesNs174 X) : Prop :=
  B.length = B'.length ∧
    ∃ e : ∀ i : ℕ, i ≤ B.length → (B.IsAbsEqPred4 i ≅ B'.IsAbsEqPred4 i),
      ((e 0 (Nat.zero_le _)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (e (i + 1) hi).hom ≫ B'.schemesCurvesDef_78 i = B.schemesCurvesDef_78 i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i < B.length,
        (B'.center i).comap (e i hi.le).hom = B.center i)

theorem SchemesCurvesNs174.closed_scheme_lt_lem {X : Scheme.{u}} (B : SchemesCurvesNs174 X) : B.SchemesCurvesNs26 B := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩ <;> simp

def IsClosedSchemePropPred {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (B : SchemesCurvesNs174 X) (IsAbsExistsPred92 : SchemesCurvesNs174 S) : Prop :=
  IsAbsExistsPred92.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ IsAbsExistsPred92.length → (IsAbsExistsPred92.IsAbsEqPred4 i ⟶ B.IsAbsEqPred4 i),
      (∀ i : ℕ, ∀ hi : i ≤ IsAbsExistsPred92.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = IsAbsExistsPred92.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        σ (i + 1) hi ≫ B.schemesCurvesDef_78 i = IsAbsExistsPred92.schemesCurvesDef_78 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        IsAbsExistsPred92.center i = (B.center i).comap (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        (σ (i + 1) hi).ker =
          idealIdealSchemeDef_4 (B.schemesCurvesDef_78 i) (B.center i) (σ i hi.le).ker)

def SchemesCurvesNs960 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (IsAbsExistsPred92 : SchemesCurvesNs174 S) (B : SchemesCurvesNs174 X) : Prop :=
  IsAbsExistsPred92.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ IsAbsExistsPred92.length → (IsAbsExistsPred92.IsAbsEqPred4 i ⟶ B.IsAbsEqPred4 i),
      (∀ i : ℕ, ∀ hi : i ≤ IsAbsExistsPred92.length, IsClosedImmersion (σ i hi)) ∧
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = IsAbsExistsPred92.isoZero.hom ≫ j) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        σ (i + 1) hi ≫ B.schemesCurvesDef_78 i = IsAbsExistsPred92.schemesCurvesDef_78 i ≫ σ i hi.le) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        B.center i = idealSchemeIdealDef_14 (σ i hi.le) (IsAbsExistsPred92.center i)) ∧
      (∀ i : ℕ, ∀ hi : i < IsAbsExistsPred92.length,
        (σ (i + 1) hi).ker =
          idealIdealSchemeDef_4 (B.schemesCurvesDef_78 i) (B.center i) (σ i hi.le).ker)

theorem SchemesCurvesNs960.schemes_curves_eq_of_supp_scheme_lem {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B : SchemesCurvesNs174 X} (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) :
    IsAbsExistsPred92.length = B.length := h.1

def SchemesCurvesNs138 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (B' : SchemesCurvesNs174 X') (B : SchemesCurvesNs174 X) : Prop :=
  B'.length = B.length ∧
    ∃ σ : ∀ i : ℕ, i ≤ B'.length → (B'.IsAbsEqPred4 i ⟶ B.IsAbsEqPred4 i),
      (σ 0 (Nat.zero_le _) ≫ B.isoZero.hom = B'.isoZero.hom ≫ φ) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        IsPullback (σ (i + 1) hi) (B'.schemesCurvesDef_78 i) (B.schemesCurvesDef_78 i) (σ i hi.le)) ∧
      (∀ i : ℕ, ∀ hi : i < B'.length,
        B'.center i = (B.center i).comap (σ i hi.le))

private def schemeDef_160 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X)
    (i : ℕ) (matrix_linear_eq_zero_lem_1390 : i = 0) : t.IsAbsEqPred4 i ⟶ s.IsAbsEqPred4 i :=
  eqToHom (congrArg t.IsAbsEqPred4 matrix_linear_eq_zero_lem_1390) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
    eqToHom (congrArg s.IsAbsEqPred4 matrix_linear_eq_zero_lem_1390).symm

theorem SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_876 {X' X : Scheme.{u}} (g : X' ⟶ X) (t : SchemesCurvesNs174 X')
    (s : SchemesCurvesNs174 X) (ht : t.length = 0) (hs : s.length = 0) :
    SchemesCurvesNs138 g t s := by
  refine ⟨ht.trans hs.symm,
    fun i hi => schemeDef_160 g t s i (Nat.eq_zero_of_le_zero (le_of_le_of_eq hi ht)),
    ?_, ?_, ?_⟩
  · simp [schemeDef_160]
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)
  · intro i hi
    exact absurd (lt_of_lt_of_eq hi ht) (Nat.not_lt_zero i)

theorem SchemesCurvesNs138.schemes_curves_eq_of_supp_scheme_lem {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {B' : SchemesCurvesNs174 X'} {B : SchemesCurvesNs174 X} (h : SchemesCurvesNs138 φ B' B) :
    B'.length = B.length := h.1

end SchemesCurvesNs936
