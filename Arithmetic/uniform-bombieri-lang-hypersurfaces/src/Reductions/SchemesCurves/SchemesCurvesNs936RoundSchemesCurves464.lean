import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936CombinationAbsExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealEqScheme
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealAbs20
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SuppAbsIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section h_step_hyp_35590

abbrev schemesCurvesDef_464 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : SchemesCurvesNs932.{u} :=
  idealDef_128 T s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)

theorem schemes_curves_le_lem_422 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ x ∈ IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult,
      idealIdealDef_62 (idealDef_228 T s) x ≤ ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := schemes_curves_le_lem_298 hG hT s
  intro x hx
  have h := schemes_curves_le_of_ideal_lem_56 (idealDef_228 T s) hB
    (IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult) hx
  exact h

theorem schemes_curves_le_lem_336 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred40 T s) :
    ∀ x : ↥(s.obj s.length),
      idealIdealDef_62 (idealDef_144 T s) x ≤ ((T.mult * schemesCurvesDef_656 T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ schemesCurvesDef_656 T s := (schemes_curves_iff_lem_36 T s).mp hcont
  have hT' : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have h_step_hyp_30152 := schemes_curves_le_lem_422 hG hT s
  intro x
  exact (schemes_curves_le_of_ideal_lem_134 hT' hs h_step_hyp_30152).2 x

theorem schemes_curves_prop_lem_1612 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred40 T s) :
    (schemesCurvesDef_464 T s).CoreArithmeticModelNs := by
  have h1 : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have core_arithmetic_eq_lem_15176 : 1 ≤ schemesCurvesDef_656 T s := (schemes_curves_iff_lem_36 T s).mp hcont
  have h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult,
      idealIdealDef_62 (idealDef_228 T s) x ≤ ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) :=
    schemes_curves_le_lem_422 hG hT s
  exact (schemes_curves_le_of_ideal_lem_134 h1 core_arithmetic_eq_lem_15176 h_step_hyp_30152).1

theorem schemes_curves_eq_of_ideal_scheme_lem_248 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    idealIdealDef_62 (J.comap (eqToHom h)) x = idealIdealDef_62 J ((eqToHom h).base x) := by
  subst h
  simp

end h_step_hyp_35590

section Round

theorem schemes_curves_prop_lem_148 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (A : SchemesCurvesNs54.{u}) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
            (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))).toSchemesCurvesNs430.SchemesCurvesNs808
      (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ schemesCurvesDef_656 T s := (schemes_curves_iff_lem_36 T s).mp hcont
  have hT' : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have hsplit := schemes_curves_prop_lem_768 hG hT s
  have h_step_hyp_30152 := schemes_curves_le_lem_422 hG hT s
  exact schemes_curves_prop_of_ideal_lem_366 hG hT' hsplit hs h_step_hyp_30152
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))

def schemesCurvesDef_766 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (A : SchemesCurvesNs54.{u}) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) :
    SchemesCurvesDataNs (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  SchemesCurvesNs430.idealSchemeDef_92
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
          (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))).toSchemesCurvesNs430
    (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length)
    (schemes_curves_prop_lem_148 hG hT A s hcont)

@[simp]
theorem schemes_curves_eq_lem_3816 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (A : SchemesCurvesNs54.{u}) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) :
    (schemesCurvesDef_766 hG hT A s hcont).length =
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)).length :=
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_874 {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (matrix_eq_zero_lem_168 : IsIdealAbsIdealIffPred2 (J.comap e.hom) c = ∅) : IsIdealAbsIdealIffPred2 J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := schemes_curves_subset_of_ideal_lem_4 k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, matrix_eq_zero_lem_168] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem schemes_curves_lt_lem_138 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) :
    0 < (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)).length := by
  have core_arithmetic_eq_lem_15176 : 1 ≤ schemesCurvesDef_656 T s := (schemes_curves_iff_lem_36 T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have h_eq_hyp_7600 : (schemesCurvesDef_464 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_1612 hG hT s hcont
  have h_le_hyp_3984 : (schemesCurvesDef_464 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) hdim
  have h_eq_hyp_3696 : (schemesCurvesDef_464 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr (schemes_curves_le_lem_336 hG hT s hcont)
  have h_step_hyp_41196 : idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) =
      A (schemesCurvesDef_464 T s) := rfl
  rw [h_step_hyp_41196]
  rcases Nat.eq_zero_or_pos (A (schemesCurvesDef_464 T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.schemesCurvesDef_52) := h_eq_hyp_7600.smooth
    have hres := (SchemesCurvesNs590.schemes_curves_iff_lem_168 (A (schemesCurvesDef_464 T s))).mp
      (hspec.schemes_curves_prop_of_ideal_scheme_lem_80 (schemesCurvesDef_464 T s) h_eq_hyp_7600 h_le_hyp_3984 h_eq_hyp_3696)
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822, h0, SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48] at hres
    have hempty : IsIdealAbsIdealIffPred2 (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s) = ∅ :=
      schemes_curves_eq_of_ideal_scheme_lem_874 (s.proj s.length ≫ T.schemesCurvesDef_52)
        (A (schemesCurvesDef_464 T s)).isoZero (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s) hres
    have h_eq_hyp_1958 := (schemes_curves_iff_of_ideal_lem_14 T.base (s.proj s.length ≫ T.schemesCurvesDef_52)
      (idealDef_228 T s) (s.ideal s.length) hm core_arithmetic_eq_lem_15176).mp hempty
    obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := schemes_curves_le_lem_298 hG hT s
    have hlt := schemes_curves_lt_of_ideal_lem_12 (idealDef_228 T s) h_step_hyp_16512
      (IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult) core_arithmetic_eq_lem_15176 h_eq_hyp_1958
    have hpi : schemesCurvesDef_656 T s =
        IsIdealAbsSchemeExistsPred (idealDef_228 T s) (IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem schemes_curves_eq_lem_4102 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (A : SchemesCurvesNs54.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred40 T s) :
    schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s =
      s.schemesCurvesDef_40 (schemesCurvesDef_766 hG hT A s hcont) hinv := by
  exact schemes_curves_prop_lem_126 hinv T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s)
    (T.mult * schemesCurvesDef_656 T s) (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)
    (schemes_curves_prop_lem_148 hG hT A s hcont)

private noncomputable def schemesCurvesDef_822 {k : Type u} [Field k] (μ : ℕ)
    (D : SchemesCurvesNs634 k) : ℕ :=
  IsIdealAbsSchemeExistsPred (IsIdealIdealExistsPred6 D.boundary D.ideal) (IsIdealAbsIdealIffPred2 D.ideal μ)

private theorem schemes_curves_eq_of_scheme_lem_338 {k : Type u} [Field k] (μ : ℕ)
    (D : SchemesCurvesNs634 k) {A : Scheme.{u}} (h : A = D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    schemesCurvesDef_822 μ (D.convex_measure_le_lem_14 (eqToIso h)) = schemesCurvesDef_822 μ D := by
  subst h
  exact congrArg (schemesCurvesDef_822 μ) (SchemesCurvesNs634.schemes_curves_eq_lem_1726 D)

private noncomputable def schemesCurvesDef_168 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (A : SchemesCurvesNs54.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesNs590 (s.proj s.length ≫ T.schemesCurvesDef_52) (idealDef_144 T s)
      (T.mult * schemesCurvesDef_656 T s) (s.boundary s.length) :=
  idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)
    (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)

private theorem schemes_curves_eq_lem_676 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (A : SchemesCurvesNs54.{u}) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred40 T s) : ∀ i : ℕ,
    (schemesCurvesDef_766 hG hT A s hcont).ideal i
      = SchemesCurvesNs590.idealAbsDef_22 (schemesCurvesDef_168 hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_324, ← ih]
      rfl

theorem schemes_curves_lt_lem_12 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred40 T s) :
    schemesCurvesDef_656 T (schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s) < schemesCurvesDef_656 T s := by
  have hs1 : 1 ≤ schemesCurvesDef_656 T s := (schemes_curves_iff_lem_36 T s).mp hcont
  have ht : 0 < (schemesCurvesDef_766 hG hT A s hcont).length :=
    schemes_curves_lt_lem_138 hG hspec hT hdim s hcont
  have val_fld_6406 : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have hsplit := schemes_curves_prop_lem_768 hG hT s
  have h_step_hyp_30152 := schemes_curves_le_lem_422 hG hT s
  have val_fld_864 : (schemesCurvesDef_766 hG hT A s hcont).boundary (schemesCurvesDef_766 hG hT A s hcont).length
      = (schemesCurvesDef_168 hG hT A s).boundary
          (schemesCurvesDef_168 hG hT A s).length := by
    exact schemes_curves_eq_of_ideal_scheme_lem_738 (schemesCurvesDef_168 hG hT A s)
      (schemesCurvesDef_168 hG hT A s).length le_rfl
  have prop_fld_2136 : (schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length
      = SchemesCurvesNs590.idealAbsDef_22 (schemesCurvesDef_168 hG hT A s) (s.ideal s.length)
          T.mult (schemesCurvesDef_168 hG hT A s).length := by
    exact schemes_curves_eq_lem_676 hG hT A s hcont (schemesCurvesDef_766 hG hT A s hcont).length
  have h_step_hyp_29154 : (schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length
      = SchemesCurvesNs590.idealAbsDef_22 (schemesCurvesDef_168 hG hT A s)
          (idealDef_128 T s (s.ideal s.length) T.mult).ideal
          (idealDef_128 T s (s.ideal s.length) T.mult).mult
          (schemesCurvesDef_168 hG hT A s).length := by
    exact prop_fld_2136
  have hempty : IsIdealAbsIdealIffPred2 ((schemesCurvesDef_168 hG hT A s).ideal
      (schemesCurvesDef_168 hG hT A s).length) (T.mult * schemesCurvesDef_656 T s) = ∅ := by
    have hres := hspec.schemes_curves_prop_of_ideal_scheme_lem_80 (schemesCurvesDef_464 T s) (schemes_curves_prop_lem_1612 hG hT s hcont)
      (le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) hdim)
      ((SchemesCurvesNs932.schemes_curves_le_lem_36 _).mpr (schemes_curves_le_lem_336 hG hT s hcont))
    have h2 := (SchemesCurvesNs590.schemes_curves_iff_lem_168 _).mp hres
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822] at h2
    exact h2
  have h_eq_hyp_2556 := schemes_curves_mem_of_ideal_lem_74 hG val_fld_6406 hsplit hs1 h_step_hyp_30152
    (schemesCurvesDef_168 hG hT A s) hempty
  have hlt : ∀ x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 (schemesCurvesDef_168 hG hT A s)
        (s.ideal s.length) T.mult (schemesCurvesDef_168 hG hT A s).length) T.mult,
      idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 (schemesCurvesDef_168 hG hT A s)
        (idealDef_228 T s) (schemesCurvesDef_656 T s)
        (schemesCurvesDef_168 hG hT A s).length) x
        < ((schemesCurvesDef_656 T s : ℕ) : ℕ∞) := by
    exact h_eq_hyp_2556
  have mvpoly_poly_submodule_exists_lem_6 := (schemes_curves_eq_of_ideal_lem_270 hG val_fld_6406 hsplit hs1 h_step_hyp_30152 (schemesCurvesDef_168 hG hT A s)
    (schemesCurvesDef_168 hG hT A s).length le_rfl).2.1
  have h_step_hyp_37802 : SchemesCurvesNs874
      ((schemesCurvesDef_766 hG hT A s hcont).boundary (schemesCurvesDef_766 hG hT A s hcont).length)
      ((schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length)
      (SchemesCurvesNs590.idealAbsDef_26 (schemesCurvesDef_168 hG hT A s)
        (idealIdealDef_36 (s.boundary s.length) (s.ideal s.length)) T.mult (schemesCurvesDef_656 T s)
        (schemesCurvesDef_168 hG hT A s).length)
      (SchemesCurvesNs590.idealAbsDef_4 (schemesCurvesDef_168 hG hT A s) (idealDef_228 T s)
        (schemesCurvesDef_656 T s) (schemesCurvesDef_168 hG hT A s).length) := by
    rw [val_fld_864, h_step_hyp_29154]
    exact mvpoly_poly_submodule_exists_lem_6
  have hT' := schemes_curves_prop_lem_1230 hG val_fld_6406 (schemesCurvesDef_766 hG hT A s hcont)
  have h_eq_hyp_4870 := hG.schemes_curves_eq_of_ideal_scheme_lem_978 _ hT' _ _ h_step_hyp_37802
  have hNM : IsIdealIdealExistsPred6
      ((schemesCurvesDef_766 hG hT A s hcont).boundary (schemesCurvesDef_766 hG hT A s hcont).length)
      ((schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length)
      = SchemesCurvesNs590.idealAbsDef_4 (schemesCurvesDef_168 hG hT A s) (idealDef_228 T s)
          (schemesCurvesDef_656 T s) (schemesCurvesDef_168 hG hT A s).length := by
    exact h_eq_hyp_4870
  obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := schemes_curves_le_lem_298 hG val_fld_6406 (schemesCurvesDef_766 hG hT A s hcont)
  have h_step_hyp_26970 : ∀ x : ↥((schemesCurvesDef_168 hG hT A s).IsAbsEqPred4
        (schemesCurvesDef_168 hG hT A s).length),
      idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 (schemesCurvesDef_168 hG hT A s)
        (idealDef_228 T s) (schemesCurvesDef_656 T s)
        (schemesCurvesDef_168 hG hT A s).length) x ≤ (AbelianHeightsNs314 : ℕ∞) := by
    intro x
    have h0 : idealIdealDef_62 (IsIdealIdealExistsPred6
        ((schemesCurvesDef_766 hG hT A s hcont).boundary (schemesCurvesDef_766 hG hT A s hcont).length)
        ((schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length)) x
          ≤ (AbelianHeightsNs314 : ℕ∞) := h_step_hyp_16512 x
    rw [hNM] at h0
    exact h0
  have key : schemesCurvesDef_656 T (s.schemesCurvesDef_40 (schemesCurvesDef_766 hG hT A s hcont) hinv)
      = schemesCurvesDef_822 T.mult
        ((schemesCurvesDef_766 hG hT A s hcont).log_exp_le_of_norm_lem_12 (schemesCurvesDef_766 hG hT A s hcont).length) := by
    have h1 : schemesCurvesDef_656 T (s.schemesCurvesDef_40 (schemesCurvesDef_766 hG hT A s hcont) hinv)
        = schemesCurvesDef_822 T.mult ((s.schemesCurvesDef_40 (schemesCurvesDef_766 hG hT A s hcont) hinv).log_exp_le_of_norm_lem_12
            (s.schemesCurvesDef_40 (schemesCurvesDef_766 hG hT A s hcont) hinv).length) := rfl
    rw [h1, SchemesCurvesDataNs.schemes_curves_eq_lem_3490 s (schemesCurvesDef_766 hG hT A s hcont) hinv ht]
    exact schemes_curves_eq_of_scheme_lem_338 T.mult
      ((schemesCurvesDef_766 hG hT A s hcont).log_exp_le_of_norm_lem_12 (schemesCurvesDef_766 hG hT A s hcont).length) _
  rw [schemes_curves_eq_lem_4102 hG hinv hT A s hcont, key]
  show IsIdealAbsSchemeExistsPred (IsIdealIdealExistsPred6
      ((schemesCurvesDef_766 hG hT A s hcont).boundary (schemesCurvesDef_766 hG hT A s hcont).length)
      ((schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length))
      (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_766 hG hT A s hcont).ideal (schemesCurvesDef_766 hG hT A s hcont).length)
        T.mult) < schemesCurvesDef_656 T s
  rw [hNM, prop_fld_2136]
  exact schemes_curves_lt_of_ideal_lem_12 _ h_step_hyp_26970 _ hs1 hlt

private theorem supp_nonempty_of_ideal_lem_2 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (supp_iff_of_ideal_scheme_lem_14 e.hom J (e.inv y)).mpr hy2

private theorem schemes_curves_eq_lem_1076 {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : IsIdealSchemeEqPred2 (fun D : SchemesCurvesNs634.{u} k => SuppStruct12 μ D) := by
  intro D A e hD
  exact ⟨supp_nonempty_of_ideal_lem_2 e D.center hD.center_nonempty,
    SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_570 _ _ _ _ _ _ hμ⟩

theorem schemes_curves_prop_lem_1174 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred40 T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, SuppStruct12 T.mult (s.log_exp_le_of_norm_lem_12 i)) (i : ℕ)
    (hi : i < (schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s).length) :
    SuppStruct12 T.mult ((schemesCurvesDef_204 hinv T (IsSchemesCurvesLePred30 T A) s).log_exp_le_of_norm_lem_12 i) := by
  have zmodDef_48 : (schemesCurvesDef_464 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_1612 hG hT s hcont
  have hd : (schemesCurvesDef_464 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_144 T s) (T.mult * schemesCurvesDef_656 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_464 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_464 T s)).mpr
      (schemes_curves_le_lem_336 hG hT s hcont)
  have ht : ∀ j < (schemesCurvesDef_766 hG hT A s hcont).length,
      SuppStruct12 T.mult ((schemesCurvesDef_766 hG hT A s hcont).log_exp_le_of_norm_lem_12 j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (schemesCurvesDef_464 T s) zmodDef_48 hd h_eq_hyp_9796 j hj,
      SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_570 _ _ _ _ _ _ hm⟩
  rw [schemes_curves_eq_lem_4102 hG hinv hT A s hcont] at hi ⊢
  exact SchemesCurvesDataNs.schemes_curves_prop_lem_182 s (schemesCurvesDef_766 hG hT A s hcont) hinv
    (fun D => SuppStruct12 T.mult D) (schemes_curves_eq_lem_1076 hm) hs ht i hi

end Round

section Loop

theorem schemes_curves_prop_lem_1596 (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56)
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (f : ℕ)
    (h : IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ f)) : IsSchemesCurvesPropPred40 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [schemes_curves_eq_lem_2750] at h
  | succ n ih =>
      intro h
      by_cases hc : IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T rc s₀ n)
      · exact ih hc
      · rw [schemes_curves_eq_lem_2428 hinv T rc s₀ n hc] at h
        exact ih h

theorem schemes_curves_le_lem_374 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    {n : ℕ} {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (hcont : IsSchemesCurvesPropPred40 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) : 2 ≤ T.mult := by
  have core_arithmetic_eq_lem_15176 : 1 ≤ schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) :=
    (schemes_curves_iff_lem_36 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))).mp hcont
  obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := schemes_curves_le_lem_298 hG hT (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))
  have hlt : IsIdealAbsSchemeExistsPred (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)))
      (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).ideal
        (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) < T.mult :=
    schemes_curves_lt_of_ideal_lem_12 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) h_step_hyp_16512
      (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).ideal
        (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) hT.one_le_mult
      (fun x _ => schemes_curves_lt_lem_94 hG hinv hspec hT hdim x)
  have hpi : schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) =
      IsIdealAbsSchemeExistsPred (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)))
        (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).ideal
          (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem schemes_curves_le_lem_454 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (s₀ : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (f : ℕ)
    (h : IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ f)) :
    schemesCurvesDef_656 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ f) + f ≤ schemesCurvesDef_656 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [schemes_curves_eq_lem_2750]
      omega
  | succ m ih =>
      intro h
      by_cases hc : IsSchemesCurvesPropPred40 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ m)
      · have core_arithmetic_exists_lem_630 := schemes_curves_eq_lem_2248 hinv T (IsSchemesCurvesLePred30 T A) s₀ m hc
        have hlt : schemesCurvesDef_656 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ (m + 1)) <
            schemesCurvesDef_656 T (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ m) := by
          rw [core_arithmetic_exists_lem_630]
          exact schemes_curves_lt_lem_12 hG hinv hspec hT hdim
            (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) s₀ m) hc
        have h_eq_hyp_6674 := ih hc
        omega
      · exfalso
        rw [schemes_curves_eq_lem_2428 hinv T (IsSchemesCurvesLePred30 T A) s₀ m hc] at h
        exact hc h

theorem schemes_curves_prop_lem_1348 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).length) :
    SuppStruct12 T.mult
      ((IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) f).log_exp_le_of_norm_lem_12 i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [schemes_curves_eq_lem_2750] at hi ⊢
      exact schemes_curves_prop_lem_1318 hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : IsSchemesCurvesPropPred40 T
          (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m)
      · have h_cont_hyp_144 : IsSchemesCurvesPropPred40 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) :=
          schemes_curves_prop_lem_1596 hinv T (IsSchemesCurvesLePred30 T A)
            (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m hc
        have hm : 2 ≤ T.mult :=
          schemes_curves_le_lem_374 hG hinv hspec hT hdim h_cont_hyp_144
        rw [schemes_curves_eq_lem_2248 hinv T (IsSchemesCurvesLePred30 T A)
          (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m hc] at hi ⊢
        exact schemes_curves_prop_lem_1174 hG hinv hspec hT hdim
          (IsAbsLePred198 hinv T (IsSchemesCurvesLePred30 T A) (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [schemes_curves_eq_lem_2428 hinv T (IsSchemesCurvesLePred30 T A)
          (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) m hc] at hi ⊢
        exact ih i hi

theorem schemes_curves_not_lem (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) :
    ¬ IsSchemesCurvesPropPred40 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)) := by
  intro h
  rw [schemes_curves_eq_lem_3908 hinv T (IsSchemesCurvesLePred30 T A)] at h
  have hle := schemes_curves_le_lem_454 hG hinv hspec hT hdim
    (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) (schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) + 1) h
  omega

theorem schemes_curves_prop_lem_576 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) :
    SuppStruct12 T.mult ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).log_exp_le_of_norm_lem_12 i) := by
  rw [schemes_curves_eq_lem_3908 hinv T (IsSchemesCurvesLePred30 T A)] at hi ⊢
  exact schemes_curves_prop_lem_1348 hG hinv hspec hT hdim
    (schemesCurvesDef_656 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) + 1) i hi

theorem schemes_curves_eq_zero_lem_28 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    {n : ℕ} {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) :
    ∀ x ∈ IsIdealAbsIdealIffPred2 ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal
        (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult,
      idealIdealDef_62 (idealDef_228 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))) x = 0 := by
  have hnc := schemes_curves_not_lem hG hinv hspec hT hdim
  have witt_subspace_eq_zero_lem_174 : schemesCurvesDef_656 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact hnc ((schemes_curves_iff_lem_36 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr coeff_ne_zero_of_val_lem))
  obtain ⟨AbelianHeightsNs314, h_step_hyp_16512⟩ := schemes_curves_le_lem_298 hG hT (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))
  have hpi : schemesCurvesDef_656 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)) =
      IsIdealAbsSchemeExistsPred (idealDef_228 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)))
        (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal
          (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) := rfl
  rw [hpi] at witt_subspace_eq_zero_lem_174
  exact (schemes_curves_iff_of_ideal_lem_6 (idealDef_228 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))) h_step_hyp_16512
    (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal
      (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult)).mp witt_subspace_eq_zero_lem_174

private theorem prod_eq_of_ideal_scheme_lem_4 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem schemes_curves_prop_lem_1542 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u})
    {n : ℕ} {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) :
    SchemesCurvesNs122.SchemesCurvesNs50
      (idealDef_128 T (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))
        ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult) := by
  refine ⟨schemes_curves_prop_lem_1230 hG hT (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)), ?_⟩
  intro x hx
  have hx' : x ∈ IsIdealAbsIdealIffPred2 ((schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).ideal
      (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A)).length) T.mult := hx
  have witt_subspace_eq_zero_lem_174 := schemes_curves_eq_zero_lem_28 hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (schemes_curves_prop_lem_768 hG hT
      (schemesCurvesDef_706 hinv T (IsSchemesCurvesLePred30 T A))).schemes_curves_prop_of_prod_lem witt_subspace_eq_zero_lem_174
  exact ⟨U, hxU, e, hU.trans (prod_eq_of_ideal_scheme_lem_4 _ _).symm⟩

end Loop

end SchemesCurvesNs936

end
