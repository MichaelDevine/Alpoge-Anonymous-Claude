import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_528 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    IsIdealAbsIdealIffPred2 (J.comap e.hom) n = ⇑e.hom ⁻¹' IsIdealAbsIdealIffPred2 J n :=
  schemes_curves_eq_of_ideal_scheme_lem_108 e J n

namespace SchemesCurvesNs430

def convex_measure_le_lem_14 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => idealIdealSchemeDef_4 (d.map j) (d.center j) J) i

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_216 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (D : X.IdealSheafData) :
    d.convex_measure_le_lem_14 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_540 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.convex_measure_le_lem_14 (i + 1) D = idealIdealSchemeDef_4 (d.map i) (d.center i) (d.convex_measure_le_lem_14 i D) := rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_432 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.idealAbsDef_24 (D :: L) i = d.convex_measure_le_lem_14 i D :: d.idealAbsDef_24 L i := by
  induction i with
  | zero => simp [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
  | succ i ih => simp [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih]

theorem schemes_curves_eq_of_ideal_scheme_lem_518 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.idealAbsDef_24 (L₁ ++ L₂) i = L₁.map (d.convex_measure_le_lem_14 i) ++ d.idealAbsDef_24 L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [SchemesCurvesNs430.schemes_curves_prop_of_ideal_scheme_lem_432, ih]

end SchemesCurvesNs430

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem schemes_curves_prop_of_ideal_scheme_lem_290 {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : SchemesCurvesNs742 π J) : SchemesCurvesNs714 (idealIdealSchemeDef_24 π J) := h.1

private theorem ideal_eq_lem_412 (s : SchemesCurvesDataNs p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      idealIdealSchemeDef_24 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((schemes_curves_prop_of_ideal_scheme_lem_290 (s.map i) (s.center i) (s.prop_fld_1030 i hi)).pow
    m).schemes_curves_eq_of_ideal_lem_188 (hA.trans hB.symm)

theorem schemes_curves_eq_lem_3422 (s : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.idealAbsDef_8 I m i = s.ideal i :=
  (s.schemes_curves_prop_of_ideal_scheme_lem_308 (ideal_eq_lem_412 s) i hi).1

theorem schemes_curves_eq_lem_1266 (s : SchemesCurvesDataNs p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.idealAbsDef_24 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih (le_of_lt hj), s.prop_fld_34 j hj]

end SchemesCurvesDataNs

private theorem schemes_curves_ne_zero_lem_92 (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem abs_le_lem_1602 (m : ℕ) : 1 ≤ IsSchemesCurvesLePred40 m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (schemes_curves_le_lem_258 h1).symm
  · have hl : schemesCurvesDef_484 m ≠ 0 := by
      rw [schemes_curves_eq_lem_3168]
      exact schemes_curves_ne_zero_lem_92 m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have coeff_ne_zero_of_val_lem : IsSchemesCurvesLePred40 m ≠ 0 := by
      rw [schemes_curves_le_lem_338 h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace SchemesCurvesNs182

def idealDef_224 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  idealIdealSchemeDef_16 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult

theorem schemes_curves_eq_lem_3034 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    idealDef_224 S s hft =
      haveI := hft
      idealIdealSchemeDef_16 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult :=
  rfl

abbrev IdealStruct82 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  SchemesCurvesNs590 (s.proj s.length ≫ S.schemesCurvesDef_52) (idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem schemes_curves_eq_of_ideal_lem_472 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    IdealStruct82 S s hft extra keep = (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ArtinGaloisNs56 :=
  rfl

theorem schemes_curves_eq_of_ideal_lem_18 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).schemesCurvesDef_52 = s.proj s.length ≫ S.schemesCurvesDef_52 :=
  SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft extra keep

theorem schemes_curves_eq_of_ideal_lem_396 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ideal = idealDef_224 S s hft :=
  rfl

theorem schemes_curves_le_lem_168 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), idealIdealDef_62 (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := h_eq_hyp_2502.schemes_curves_le_lem_106 S hV hO s.schemesCurvesDef_138 s.length
    (le_of_eq (SchemesCurvesDataNs.schemes_curves_eq_lem_2562 s).symm)
  intro x
  exact h x

theorem schemes_curves_prop_lem_948 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult).Nonempty) :
    IdealStruct26 (s.ideal s.length) S.mult :=
  ⟨(schemes_curves_le_of_ideal_lem_22 _ _).2 (schemes_curves_le_lem_168 h_eq_hyp_2502 S hV hO s), coeff_ne_zero_of_val_lem⟩

theorem schemes_curves_prop_of_ideal_lem_58 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).IsSchemesCurvesIffPred20 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h := hVc.smooth
    rwa [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft extra keep] at h
  have h_finite_hyp_50 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) := hft
  have key : ∀ y : ↥(s.obj s.length),
      idealIdealDef_62 (idealDef_224 S s hft) y ≤ ((IsSchemesCurvesLePred40 S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult = ∅
    · have h_step_hyp_50722 : idealDef_224 S s hft = ⊤ :=
        schemes_curves_eq_of_ideal_scheme_lem_432 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
          (s.ideal s.length) hm hempty
      intro y
      rw [h_step_hyp_50722, ideal_eq_zero_lem_46]
      exact zero_le
    · have coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : IdealStruct26 (s.ideal s.length) S.mult :=
        schemes_curves_prop_lem_948 h_eq_hyp_2502 S hV hO s coeff_ne_zero_of_val_lem
      have htune := h_eq_hyp_2502.val_fld_6468.schemes_curves_eq_lem_1250 S.base (s.obj s.length)
        (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult hm hmax
        (IsSchemesCurvesLePred40 S.mult) (abs_le_lem_1602 S.mult)
      have heq : idealDef_224 S s hft =
          idealIdealSchemeDef_10 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
            (IsSchemesCurvesLePred40 S.mult) :=
        schemes_curves_eq_of_ideal_scheme_lem_424 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (schemes_curves_le_of_ideal_lem_22 _ _).1 htune.2 y
  intro x
  rw [schemes_curves_eq_of_ideal_lem_396 S s hft extra keep, SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 S s hft extra keep]
  exact key x

private theorem ideal_eq_of_scheme_lem_74 {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem schemes_curves_prop_of_ideal_lem_244 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).IsSchemesCurvesPropPred64 hVc.val_fld_6262 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h := hVc.smooth
    rwa [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft extra keep] at h
  have h_finite_hyp_50 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) := hft
  have key : SchemesCurvesNs350 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (idealDef_224 S s hft)
      (IsSchemesCurvesLePred40 S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | IsSumExistsPred28
    · have h1 : IsSchemesCurvesLePred40 S.mult = 1 := schemes_curves_le_lem_258 (by omega)
      rw [h1]
      exact schemes_curves_eq_zero_of_ideal_lem_10 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (idealDef_224 S s hft)
    · rcases Set.eq_empty_or_nonempty (IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult) with hempty | coeff_ne_zero_of_val_lem
      · have htop : idealDef_224 S s hft = ⊤ :=
          schemes_curves_eq_of_ideal_scheme_lem_432 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine schemes_curves_prop_of_ideal_lem_64 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) ?_
        intro i _
        rw [ideal_eq_of_scheme_lem_74]
        exact le_top
      · have hmax : IdealStruct26 (s.ideal s.length) S.mult :=
          schemes_curves_prop_lem_948 h_eq_hyp_2502 S hV hO s coeff_ne_zero_of_val_lem
        have matrix_linear_eq_lem_5150 : IsSchemesCurvesLePred40 S.mult = (S.mult - 1) * schemesCurvesDef_484 S.mult := schemes_curves_le_lem_338 IsSumExistsPred28
        have h_dvd_hyp_98 := h_eq_hyp_2502.val_fld_6468.ideal_scheme_eq_lem_2
        unfold SchemesCurvesNs936.IdealSchemeStruct4 at h_dvd_hyp_98
        have h_eq_hyp_7790 := h_dvd_hyp_98 S.base (s.obj s.length) (s.proj s.length ≫ S.schemesCurvesDef_52)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have h_closed_hyp_32 : idealDef_224 S s hft =
            idealIdealSchemeDef_10 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
              ((S.mult - 1) * schemesCurvesDef_484 S.mult) := by
          rw [← matrix_linear_eq_lem_5150]
          exact schemes_curves_eq_of_ideal_scheme_lem_424 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
        refine schemes_curves_prop_of_ideal_lem_64 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) ?_
        intro i hi
        rw [matrix_linear_eq_lem_5150] at hi
        rw [h_closed_hyp_32, matrix_linear_eq_lem_5150]
        exact h_eq_hyp_7790 i hi
  exact key

theorem schemes_curves_prop_of_ideal_lem_274 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : SchemesCurvesNs54.{u}) (hspec : SchemesCurvesNs880 P j A B)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult = ∅) :
    (A (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h := hVc.smooth
    rwa [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft extra keep] at h
  have h_finite_hyp_50 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) := hft
  have h_step_hyp_50722 : idealDef_224 S s hft = ⊤ :=
    schemes_curves_eq_of_ideal_scheme_lem_432 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
      (s.ideal s.length) hm hempty
  have h_step_hyp_15650 : j < (SchemesCurvesNs504.idealDef_54 S s hft extra keep).boundary.length := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 S s hft extra keep]
    exact hj
  have h1 : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ideal = ⊤ := by
    rw [schemes_curves_eq_of_ideal_lem_396 S s hft extra keep]
    exact h_step_hyp_50722
  have hcs : IsIdealAbsIdealIffPred2 (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ideal
      (SchemesCurvesNs504.idealDef_54 S s hft extra keep).mult = ∅ := by
    rw [h1, SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 S s hft extra keep]
    exact ideal_eq_lem_438 _ (abs_le_lem_1602 S.mult)
  exact hspec.val_fld_4784 _ hVc hP
    (schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s hft extra keep hVc)
    (schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s hft extra keep hVc) h_step_hyp_15650 hcs

private theorem supp_le_of_ideal_lem_2 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : SchemesCurvesNs430 X} (artin_galois_eq_lem_782 : d.SchemesCurvesNs808 p I m E)
    (D : X.IdealSheafData) (hD : IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m ∩ ((d.convex_measure_le_lem_14 i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216, schemes_curves_eq_of_ideal_scheme_lem_528,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have h_eq_hyp_6674 := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 d I m i (artin_galois_eq_lem_782.schemes_curves_exists_lem_46 i hilt)
      have hsub := h_eq_hyp_2502.val_fld_592 (d.map i) (d.center i) (d.prop_fld_1030 i hilt)
        (d.idealAbsDef_8 I m i) (d.idealAbsDef_8 I m (i + 1)) m heq (artin_galois_eq_lem_782.prop_fld_1038 i hilt)
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_540] at hx2
      have hmem : ⇑(d.map i) x ∈
          IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m ∩ ((d.convex_measure_le_lem_14 i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          supp_subset_of_ideal_scheme_lem_30 (d.map i) (d.center i) (d.convex_measure_le_lem_14 i D) hx2⟩
      rw [h_eq_hyp_6674] at hmem
      simp at hmem

private theorem schemes_curves_prop_of_ideal_supp_lem_58 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : SchemesCurvesNs430 X}
    (artin_galois_eq_lem_782 : d.SchemesCurvesNs808 p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥X) = ∅) :
    d.SchemesCurvesNs808 p I m (L₂ ++ L₃) := by
  refine ⟨artin_galois_eq_lem_782.schemes_curves_exists_lem_46, artin_galois_eq_lem_782.prop_fld_1038, artin_galois_eq_lem_782.schemes_curves_subset_lem_8, ?_⟩
  intro i hi
  have h1 := artin_galois_eq_lem_782.schemes_curves_subset_lem i hi
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_518] at h1
  rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_518]
  refine SchemesCurvesBaseNs2.schemes_curves_prop_of_ideal_supp_lem_8 (SchemesCurvesBaseNs2.schemes_curves_prop_of_ideal_lem_250 h1) ?_
  intro D hD
  obtain ⟨CoreArithmeticNs646, hD0, h_step_hyp_25818⟩ := List.mem_map.mp hD
  subst h_step_hyp_25818
  have hdis := supp_le_of_ideal_lem_2 h_eq_hyp_2502 artin_galois_eq_lem_782 CoreArithmeticNs646 (hsep CoreArithmeticNs646 hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m := artin_galois_eq_lem_782.prop_fld_1038 i hi hx2
  have hmem : x ∈ IsIdealAbsIdealIffPred2 (d.idealAbsDef_8 I m i) m ∩
      ((d.convex_measure_le_lem_14 i CoreArithmeticNs646).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem schemes_curves_prop_of_ideal_scheme_lem_222 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X) (hd : d.length = 0) :
    d.SchemesCurvesNs808 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem schemes_curves_le_of_ideal_scheme_lem_82 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : SchemesCurvesNs590 p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toSchemesCurvesNs174.length = 0)
    (hempty : IsIdealAbsIdealIffPred2 I m = ∅) (matrix_eq_zero_lem_168 : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toSchemesCurvesNs174.length,
      IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).idealAbsDef_8 I m i) m =
        IsIdealAbsIdealIffPred2 (t.ideal i) n' := by
  have h_step_hyp_38666 : IsIdealAbsIdealIffPred2 J n' = ∅ := by
    rw [matrix_eq_zero_lem_168]
    exact ideal_eq_lem_438 n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).idealAbsDef_8 I m 0) m = ∅ := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, schemes_curves_eq_of_ideal_scheme_lem_528, hempty, Set.preimage_empty]
  have h2 : IsIdealAbsIdealIffPred2 (t.ideal 0) n' = ∅ := by
    rw [t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, schemes_curves_eq_of_ideal_scheme_lem_528, h_step_hyp_38666, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem schemes_curves_prop_of_ideal_supp_lem_112 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : IdealStruct26 I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (h_step_hyp_40588 : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, IsIdealAbsIdealIffPred2 I m ∩ (D.support : Set ↥X) = ∅)
    (t : SchemesCurvesNs590 p (idealIdealSchemeDef_16 k p I m) (IsSchemesCurvesLePred40 m) (L₁ ++ L₃)) :
    ∃ h_step_hyp_17616 : (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).SchemesCurvesNs808 p I m E₀,
      ∀ i ≤ t.toSchemesCurvesNs174.length,
        IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).idealAbsDef_8 I m i) m =
          IsIdealAbsIdealIffPred2 (t.ideal i) (IsSchemesCurvesLePred40 m) := by
  subst h_step_hyp_40588
  have h_eq_hyp_5946 := h_eq_hyp_2502.val_fld_6468.schemes_curves_eq_lem_2784 k X p I m hm hmax (L₁ ++ L₃)
    (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174)
  have h_step_hyp_31626 : (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).SchemesCurvesNs808 p (idealIdealSchemeDef_16 k p I m) (IsSchemesCurvesLePred40 m)
      (L₁ ++ L₃) := (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 t).schemes_curves_prop_of_ideal_scheme_lem_512
  have h_eq_hyp_4534 : (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).SchemesCurvesNs808 p I m (L₁ ++ L₃) := h_eq_hyp_5946.1.mpr h_step_hyp_31626
  refine ⟨schemes_curves_prop_of_ideal_supp_lem_58 h_eq_hyp_2502 L₂ h_eq_hyp_4534 hsep, ?_⟩
  intro i hi
  have h2 := h_eq_hyp_5946.2.1 h_eq_hyp_4534 i (by rw [SchemesCurvesNs430.schemes_curves_eq_lem_852]; exact hi)
  have h3 : (SchemesCurvesNs430.schemesCurvesDef_538 t.toSchemesCurvesNs174).idealAbsDef_8 (idealIdealSchemeDef_16 k p I m) (IsSchemesCurvesLePred40 m) i =
      t.ideal i :=
    SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_564 (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 t) i
      (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => IsIdealAbsIdealIffPred2 Z (IsSchemesCurvesLePred40 m)) h3)

theorem schemes_curves_prop_lem_126 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (T : SchemesCurvesNs932.{u}) (P : ℕ → Prop) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (j : ℕ) (hspec : SchemesCurvesNs880 P j (A j) B)
    (rc : (S' : SchemesCurvesNs932.{u}) → S'.dim ≤ T.dim → ℕ → S'.ArtinGaloisNs56)
    (hrc : ∀ (S' : SchemesCurvesNs932.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (hdim : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim ≤ T.dim)
    (hP : P (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ artin_galois_eq_lem_782 :
        (SchemesCurvesNs430.schemesCurvesDef_538
            (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174).SchemesCurvesNs808
          (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult (s.boundary s.length),
      SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep j =
          s.schemesCurvesDef_40
            ((SchemesCurvesNs430.schemesCurvesDef_538
                (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174).idealSchemeDef_92
              (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
              (s.boundary s.length) artin_galois_eq_lem_782) hinv ∧
        ∀ i ≤ (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174.length,
          IsIdealAbsIdealIffPred2
              ((SchemesCurvesNs430.schemesCurvesDef_538
                  (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174).idealAbsDef_8
                (s.ideal s.length) S.mult i) S.mult =
            IsIdealAbsIdealIffPred2 ((A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).ideal i)
              (IsSchemesCurvesLePred40 S.mult) := by
  have h_step_hyp_41196 : SchemesCurvesNs346.idealDef_188 hinv T rc S s extra keep j =
      SchemesCurvesNs346.schemesCurvesDef_58 hinv s
        (SchemesCurvesNs430.schemesCurvesDef_538 (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174) := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_520 hinv T rc S s extra keep j hft hdim,
      hrc (SchemesCurvesNs504.idealDef_54 S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) := by
    have h := hVc.smooth
    rwa [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft extra keep] at h
  have h_finite_hyp_50 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52) := hft
  by_cases hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174.length = 0 :=
      schemes_curves_prop_of_ideal_lem_274 h_eq_hyp_2502 P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have h_step_hyp_53178 : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).ideal = ⊤ := by
      rw [schemes_curves_eq_of_ideal_lem_396 S s hft extra keep]
      exact schemes_curves_eq_of_ideal_scheme_lem_432 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
        (s.ideal s.length) hm hempty
    have artin_galois_eq_lem_782 : (SchemesCurvesNs430.schemesCurvesDef_538
        (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep)).toSchemesCurvesNs174).SchemesCurvesNs808
        (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult (s.boundary s.length) :=
      schemes_curves_prop_of_ideal_scheme_lem_222 (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((SchemesCurvesNs430.schemes_curves_eq_lem_852 _).trans hlen)
    exact ⟨artin_galois_eq_lem_782, h_step_hyp_41196.trans (SchemesCurvesNs504.schemes_curves_eq_lem_2520 hinv s _ artin_galois_eq_lem_782),
      schemes_curves_le_of_ideal_scheme_lem_82
        (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep))
        (s.ideal s.length) S.mult (IsSchemesCurvesLePred40 S.mult) hlen hempty h_step_hyp_53178
        (abs_le_lem_1602 S.mult)⟩
  · have coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : IdealStruct26 (s.ideal s.length) S.mult :=
      schemes_curves_prop_lem_948 h_eq_hyp_2502 S hV hO s coeff_ne_zero_of_val_lem
    obtain ⟨artin_galois_eq_lem_782, hcos⟩ := schemes_curves_prop_of_ideal_supp_lem_112 h_eq_hyp_2502 (s.proj s.length ≫ S.schemesCurvesDef_52)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (SchemesCurvesNs504.idealDef_54 S s hft extra keep))
    exact ⟨artin_galois_eq_lem_782, h_step_hyp_41196.trans (SchemesCurvesNs504.schemes_curves_eq_lem_2520 hinv s _ artin_galois_eq_lem_782), hcos⟩

end SchemesCurvesNs182

end SchemesCurvesNs936

end
