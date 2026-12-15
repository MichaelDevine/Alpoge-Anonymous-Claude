import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

def SchemesCurvesNs462 {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure SchemesCurvesNs50 (T : SchemesCurvesNs932.{u}) : Prop where
  valid : T.CoreArithmeticModelNs
  prop_fld_2180 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, SchemesCurvesNs462 T.boundary T.ideal x

theorem SchemesCurvesNs50.schemes_curves_prop_lem_702 {T : SchemesCurvesNs932.{u}}
    (h : SchemesCurvesStruct238 T) : SchemesCurvesNs50 T :=
  ⟨h.valid, fun x _ => h.monomial x⟩

structure SuppStruct8 (P : ℕ → Prop) (F : SchemesCurvesNs54.{u}) : Prop where
  val_fld_5172 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i < (F T).length,
        (↑((F T).center i).support : Set ↥((F T).IsAbsEqPred4 i)) ⊆
          SchemesCurvesNs590.IsSuppIffPred (F T) i
  cert :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i < (F T).length,
        SchemesCurvesNs542 ((F T).IsAbsEqPred4 i) (SchemesCurvesNs590.schemesCurvesDef_454 (F T) i) ((F T).ideal i) T.mult
          (SchemesCurvesNs590.IsSuppIffPred (F T) i) ((F T).center i)
  base_change :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.injDef L f).scheme.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
          SchemesCurvesNs50 ((T.injDef L f).idealDef_138 E') →
            P ((T.injDef L f).idealDef_138 E').dim →
              SchemesCurvesNs566
                (Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
                (F ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (F T).toSchemesCurvesNs174
  val_fld_6256 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
        (E' : List (T.injDef L f).scheme.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef L f).boundary E' →
          SchemesCurvesNs50 ((T.injDef L f).idealDef_138 E') →
            P ((T.injDef L f).idealDef_138 E').dim →
              SchemesCurvesNs138
                (Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
                (F ((T.injDef L f).idealDef_138 E')).toSchemesCurvesNs174 (F T).toSchemesCurvesNs174
  center_eq :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i < (F T).length,
        (F T).center i = idealSchemeIdealDef_12 ((F T).ideal i) T.mult ((F T).boundary i)
  val_fld_2388 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i < (F T).length, IsIdealAbsIdealExistsPred12 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  matrix_linear_le_lem_318 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ t, t + 1 < (F T).length →
        (sum_eq_lem_20 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (sum_eq_lem_20 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  val_fld_5886 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i ≤ (F T).length, ∀ x ∈ IsIdealAbsIdealIffPred2 ((F T).ideal i) T.mult,
        SchemesCurvesNs462 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ i < (F T).length, (↑((F T).center i).support : Set ↥((F T).IsAbsEqPred4 i)).Nonempty
  schemes_curves_prop_of_ideal_scheme_lem_80 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      SchemesCurvesNs590.IsSchemesCurvesIffPred30 (F T)
  val_fld_6136 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
            SchemesCurvesNs50 ((T.schemeDef_36 Y q h).idealDef_138 E') →
              P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
                SchemesCurvesNs566 h
                  (F ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174 (F T).toSchemesCurvesNs174
  val_fld_3690 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
            SchemesCurvesNs50 ((T.schemeDef_36 Y q h).idealDef_138 E') →
              P ((T.schemeDef_36 Y q h).idealDef_138 E').dim →
                SchemesCurvesNs138 h
                  (F ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174 (F T).toSchemesCurvesNs174
  val_fld_4784 :
    ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T → P T.dim →
      IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅ → (F T).length = 0

def IsSchemeEqZeroPred : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      SchemesCurvesNs50 (T.schemeDef_36 Y q h) →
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

theorem schemes_curves_eq_lem_902 (H : IsSchemeEqZeroPred.{u}) : IsSchemeEqZeroPred2.{u} := by
  intro T hT Y q h _ hq hT'
  exact H T (SchemesCurvesNs50.schemes_curves_prop_lem_702 hT) Y q h hq
    (SchemesCurvesNs50.schemes_curves_prop_lem_702 hT')

end SchemesCurvesNs122

end SchemesCurvesNs936

end
