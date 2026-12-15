import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

def IsIdealLtPred2 (n : ℕ) (L : SchemesCurvesNs54.{u}) : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.injDef K f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
      ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs →
      ((T.injDef K f).idealDef_138 E').dim < n →
      SchemesCurvesNs138 (schemesCurvesDef_180 T K f)
        (L ((T.injDef K f).idealDef_138 E')).toSchemesCurvesNs174 (L T).toSchemesCurvesNs174

def IsIdealSurjSchemeLtPred (n : ℕ) (L : SchemesCurvesNs54.{u}) : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.schemesCurvesDef_52 = q →
      ∀ (E' : List Y.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
        ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
        ((T.schemeDef_36 Y q h).idealDef_138 E').dim < n →
        SchemesCurvesNs138 h
          (L ((T.schemeDef_36 Y q h).idealDef_138 E')).toSchemesCurvesNs174 (L T).toSchemesCurvesNs174

theorem schemes_curves_prop_lem_908 (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) : IsIdealLtPred2 n L :=
  hL.val_fld_6256

theorem schemes_curves_prop_lem_1656 (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) : IsIdealSurjSchemeLtPred n L :=
  hL.val_fld_3690

private theorem schemes_curves_prop_lem_464 (L : SchemesCurvesNs54.{u}) {A B : SchemesCurvesNs932.{u}} (h : A = B) :
    HEq (L A).toSchemesCurvesNs174 (L B).toSchemesCurvesNs174 := by
  cases h; rfl

structure IdealSchemeStruct46 : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  ideal_ne_lem_38 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (schemesCurvesDef_180 T K f) ≠ ⊤
  schemes_curves_prop_of_ideal_lem_390 :
    ∀ (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData)
      (h_le_hyp_9772 : j < E'.length)
      (hD : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_180 T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.injDef K f).scheme.IdealSheafData)
      (h_step_hyp_24462 : List (T.injDef K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (schemesCurvesDef_180 T K f))
      (h_step_hyp_50936 : SchemesCurvesNs932.SchemesCurvesNs256
        (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))
        (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((idealDef_18 T j hj I₀ E₀).injDef K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ⟶ ((idealDef_18 T j hj I₀ E₀).injDef K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        SchemesCurvesNs932.SchemesCurvesNs256 ((idealDef_18 T j hj I₀ E₀).injDef K f).boundary E'' ∧
        e ≫ schemesCurvesDef_180 (idealDef_18 T j hj I₀ E₀) K f =
          idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
            (E'.get ⟨j, h_le_hyp_9772⟩) hD ∧
        e ≫ (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemesCurvesDef_52 =
          (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52 ∧
        SchemesCurvesNs932.SchemesCurvesNs256
          (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
            (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.injDef K f).subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
              ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
              (I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
                (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).CoreArithmeticModelNs →
          (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').CoreArithmeticModelNs) ∧
        (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').dim =
          ((T.injDef K f).subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
              ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52)
              (I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
                (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).dim
  val_fld_6134 :
    ∀ (T : SchemesCurvesNs932.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.injDef K f).scheme.IdealSheafData),
      idealDef_126 ((T.injDef K f).idealDef_138 E') =
        (idealDef_126 T).comap (schemesCurvesDef_180 T K f)
  val_fld_1634 :
    ∀ (T : SchemesCurvesNs932.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData),
      SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary →
      j < E'.length →
      SchemesCurvesNs932.SchemesCurvesNs256
        (List.take (E'.length - 1)
          ((idealDef_74 ((T.injDef K f).idealDef_138 E')).eraseIdx j))
        (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
          (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j)))
  val_fld_512 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.IsSchemesCurvesIffPred20 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
        ∀ (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary →
          ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs →
          idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
            (idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f) →
          idealDef_6 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
            (idealDef_6 T j hj).comap (schemesCurvesDef_180 T K f)
  val_fld_1658 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.IsSchemesCurvesIffPred20 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.injDef K f).scheme.IdealSheafData),
        SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E' →
        ∀ (h_le_hyp_9772 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary →
          ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs →
          idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
            (idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f) →
          SchemesCurvesNs932.SchemesCurvesNs256
            (List.take (E'.length - 1)
              ((idealDef_294 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772).eraseIdx j))
            (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
              (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)))

private theorem schemes_curves_prop_of_ideal_lem_376 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_50832 : IdealSchemeStruct46.{u}) (n : ℕ) (L : SchemesCurvesNs54.{u})
    (hfe : IsIdealLtPred2 n L) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSurjSchemeLtPred n L) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
    (h_le_hyp_9772 : j < E'.length)
    (hcs' : (IsIdealAbsIdealIffPred2 ((T.injDef K f).idealDef_138 E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, h_le_hyp_9772⟩ = (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_180 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_24462 : List (T.injDef K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (schemesCurvesDef_180 T K f))
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))
      (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_step_hyp_43026 : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs)
    (h_mem_hyp_2832 : (idealDef_18 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 I₀' h_step_hyp_24462).CoreArithmeticModelNs) :
    SchemesCurvesNs138
      (idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (L (idealDef_18 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 I₀' h_step_hyp_24462)).toSchemesCurvesNs174
      (L (idealDef_18 T j hj I₀ E₀)).toSchemesCurvesNs174 := by
  obtain ⟨E'', e, h_lt_hyp_826, h_step_hyp_4910, ha, hb, hc, h_step_hyp_12674, h_mem_hyp_2844, hfd⟩ :=
    h_step_hyp_50832.schemes_curves_prop_of_ideal_lem_390 T j hj K f E' h_le_hyp_9772 hD I₀ E₀ I₀' h_step_hyp_24462 hI hE
  have h_eq_hyp_9254 : (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').CoreArithmeticModelNs := h_mem_hyp_2844 h_mem_hyp_2832
  have h_log_hyp_324 : (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.injDef K f).idealDef_138 E') hV' hcs' j h_le_hyp_9772 I₀' h_step_hyp_24462)
      h_le_hyp_68
  have h_lt_hyp_810 : (idealDef_18 T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (idealDef_18 T j hj I₀ E₀) h_step_hyp_43026 h_lt_hyp_810 K f E'' ha h_eq_hyp_9254 h_log_hyp_324
  have hsq : idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
        (E'.get ⟨j, h_le_hyp_9772⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ schemesCurvesDef_180 T K f :=
    schemes_curves_eq_of_ideal_scheme_lem_878 (schemesCurvesDef_180 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_le_hyp_9772⟩) hD
  have coreArithmeticDef_2274 : (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι := by
    have linear_recurrence_eq_lem_486 := h_step_hyp_50832.comap_comap _ _ _ e
      (schemesCurvesDef_180 (idealDef_18 T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have linear_recurrence_eq_lem_500 := congrArg
      (fun (φ : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ⟶ (idealDef_18 T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have linear_recurrence_eq_lem_320 := h_step_hyp_50832.comap_comap _ _ _
      (idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have linear_recurrence_eq_lem_844 := congrArg
      (fun (φ : (E'.get ⟨j, h_le_hyp_9772⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have linear_recurrence_eq_lem_372 := h_step_hyp_50832.comap_comap _ _ _ (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι
      (schemesCurvesDef_180 T K f) I₀
    have core_arithmetic_le_of_matrix_zmod_lem := congrArg
      (fun (I : (T.injDef K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι) hI
    exact linear_recurrence_eq_lem_486.trans (linear_recurrence_eq_lem_500.trans (linear_recurrence_eq_lem_320.trans (linear_recurrence_eq_lem_844.trans (linear_recurrence_eq_lem_372.symm.trans core_arithmetic_le_of_matrix_zmod_lem.symm))))
  have h_step_hyp_40160 : ((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))
      = idealDef_18 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 I₀' h_step_hyp_24462 :=
    congrArg (fun I => (T.injDef K f).subst (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) I
        (List.map (fun (D : (T.injDef K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))) coreArithmeticDef_2274
  have hbe : SchemesCurvesNs932.SchemesCurvesNs256
      ((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))) := h_step_hyp_12674.symm
  have hva : (((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).CoreArithmeticModelNs := by
    rw [h_step_hyp_40160]; exact h_mem_hyp_2832
  have h_diff_on_diff_hyp_6 : (((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j)))).dim < n := by
    rw [h_step_hyp_40160]
    exact lt_of_lt_of_le
      (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 ((T.injDef K f).idealDef_138 E') hV' hcs' j h_le_hyp_9772 I₀' h_step_hyp_24462)
      h_le_hyp_68
  have h2 := @polynomial_rings_eq_of_mvpoly_poly_lem_560 (((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'') h_eq_hyp_9254 h_log_hyp_324
      (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
      ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e h_lt_hyp_826 h_step_hyp_4910 hc
      (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))) hbe hva h_diff_on_diff_hyp_6
  have h4 : SchemesCurvesNs138
      (idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
        (E'.get ⟨j, h_le_hyp_9772⟩) hD)
      (L (((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
          (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
          ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).idealDef_138
          (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
            (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))))).toSchemesCurvesNs174
      (L (idealDef_18 T j hj I₀ E₀)).toSchemesCurvesNs174 := by
    rw [← hb]
    exact h2.comp h1
  have h_step_hyp_41426 : (L (((((idealDef_18 T j hj I₀ E₀).injDef K f).idealDef_138 E'').schemeDef_36
        (E'.get ⟨j, h_le_hyp_9772⟩).subscheme
        ((E'.get ⟨j, h_le_hyp_9772⟩).subschemeι ≫ (T.injDef K f).schemesCurvesDef_52) e).idealDef_138
        (List.map (fun D => D.comap (E'.get ⟨j, h_le_hyp_9772⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_hyp_24462.eraseIdx j))))).toSchemesCurvesNs174
      = (L (idealDef_18 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 I₀' h_step_hyp_24462)).toSchemesCurvesNs174 :=
    eq_of_heq (schemes_curves_prop_lem_464 L h_step_hyp_40160)
  exact (congrArg (fun t : SchemesCurvesNs174 (E'.get ⟨j, h_le_hyp_9772⟩).subscheme =>
      SchemesCurvesNs138
        (idealSchemeDef_4 T j hj I₀ E₀ (T.injDef K f).scheme (schemesCurvesDef_180 T K f)
          (E'.get ⟨j, h_le_hyp_9772⟩) hD) t (L (idealDef_18 T j hj I₀ E₀)).toSchemesCurvesNs174) h_step_hyp_41426).mp h4

theorem schemes_curves_prop_lem_1496 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (h_step_hyp_50832 : IdealSchemeStruct46.{u}) (n : ℕ) (L : SchemesCurvesNs54.{u})
    (hfe : IsIdealLtPred2 n L) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : IsIdealSurjSchemeLtPred n L) (j : ℕ) :
    IdealStruct16 n L j := by
  constructor
  · intro T hV hdim hO h_step_hyp_40508 hj hcs K h_step_hyp_60782 instC f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs'
      IsConvexMeasureExistsPred82 hZ'
    exact schemes_curves_prop_of_ideal_lem_376 hres h_step_hyp_52744 h_step_hyp_50832 n L hfe polynomial_rings_eq_of_mvpoly_poly_lem_560 j T hV hdim hj hcs K f E' hV' h_le_hyp_68
      h_le_hyp_9772 hcs' (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534)
      (idealDef_126 T) (idealDef_74 T)
      (idealDef_126 ((T.injDef K f).idealDef_138 E'))
      (idealDef_74 ((T.injDef K f).idealDef_138 E'))
      (h_step_hyp_50832.val_fld_6134 T K f E')
      (h_step_hyp_50832.val_fld_1634 T j hj K f E' h_step_hyp_35208 h_step_hyp_61534 h_le_hyp_9772)
      (h_step_hyp_52744.prop_fld_1954 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
      (h_step_hyp_52744.prop_fld_1954 ((T.injDef K f).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 hZ')
  · intro T hV hdim hO h_step_hyp_40508 hj hcs K h_step_hyp_60782 instC f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772 hcs'
      IsConvexMeasureExistsPred82 hZ'
    have hZ2 : idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 ≠ ⊤ := by
      rw [hZ']
      exact h_step_hyp_50832.ideal_ne_lem_38 T K f (idealDef_124 T j hj) IsConvexMeasureExistsPred82
    exact schemes_curves_prop_of_ideal_lem_376 hres h_step_hyp_52744 h_step_hyp_50832 n L hfe polynomial_rings_eq_of_mvpoly_poly_lem_560 j T hV hdim hj hcs K f E' hV' h_le_hyp_68
      h_le_hyp_9772 hcs' (schemes_curves_eq_of_ideal_lem_222 T j hj K f E' h_le_hyp_9772 h_step_hyp_61534)
      (idealDef_6 T j hj) (idealDef_294 T j hj)
      (idealDef_6 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
      (idealDef_294 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772)
      (h_step_hyp_50832.val_fld_512 T hV hO j hj K f E' h_step_hyp_35208 h_le_hyp_9772 h_step_hyp_61534 hV' hZ')
      (h_step_hyp_50832.val_fld_1658 T hV hO j hj K f E' h_step_hyp_35208 h_le_hyp_9772 h_step_hyp_61534 hV' hZ')
      (h_step_hyp_52744.prop_fld_1320 T hV hO h_step_hyp_40508 j hj IsConvexMeasureExistsPred82)
      (h_step_hyp_52744.prop_fld_1320 ((T.injDef K f).idealDef_138 E') hV' h_eq_hyp_4800 h_eq_hyp_5752 j h_le_hyp_9772 hZ2)

theorem schemes_curves_prop_lem_214
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_step_hyp_12150 : IdealStruct66.{u})
    (h_step_hyp_50832 : IdealSchemeStruct46.{u}) (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ)
    (h_step_hyp_22504 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs138 (schemesCurvesDef_180 T K f)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j ((T.injDef K f).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) :=
  schemes_curves_prop_lem_1344 hres h_step_hyp_52744 hbc h_step_hyp_12150 n L j
    (schemes_curves_prop_lem_1496 hres h_step_hyp_52744 h_step_hyp_50832 n L
      (schemes_curves_prop_lem_908 n L O hL)
      (schemes_curves_prop_lem_1656 n L O hL) j)
    h_step_hyp_22504 T hV hdim hO h_step_hyp_40508 hj K f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772

theorem schemes_curves_prop_lem_228
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (hbc : SchemesCurvesNs70.SchemeIdealSurjStruct.{u}) (h_step_hyp_12150 : IdealStruct66.{u})
    (h_step_hyp_50832 : IdealSchemeStruct46.{u}) (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ)
    (h_step_hyp_22504 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hj : j < T.boundary.length),
      T.dim ≤ n → T.IsSchemesCurvesIffPred20 → T.IsSchemesCurvesPropPred64 hV.val_fld_6262 →
      IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ ∅ → SchemesCurvesNs70.IsSchemesCurvesPropPred6 hres L j T hV hj)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (h_step_hyp_40508 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (T.injDef K f).boundary E')
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (h_le_hyp_68 : ((T.injDef K f).idealDef_138 E').dim ≤ n)
    (h_eq_hyp_4800 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesIffPred20)
    (h_eq_hyp_5752 : ((T.injDef K f).idealDef_138 E').IsSchemesCurvesPropPred64 hV'.val_fld_6262)
    (h_le_hyp_9772 : j < E'.length) :
    SchemesCurvesNs566 (schemesCurvesDef_180 T K f)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j ((T.injDef K f).idealDef_138 E')).toSchemesCurvesNs174)
      (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174) :=
  schemes_curves_prop_lem_1518 hres h_step_hyp_52744 hbc h_step_hyp_12150 n L j
    (schemes_curves_prop_lem_1496 hres h_step_hyp_52744 h_step_hyp_50832 n L
      (schemes_curves_prop_lem_908 n L O hL)
      (schemes_curves_prop_lem_1656 n L O hL) j)
    h_step_hyp_22504
    (fun S hS h_step_hyp_20084 h_step_hyp_34482 h_mem_hyp_3828 h_mem_hyp_3684 i hi =>
      supp_lt_lem_14 hres h_step_hyp_52744 n L O hL j S hS h_step_hyp_20084 h_step_hyp_34482 h_mem_hyp_3828 h_mem_hyp_3684 i hi)
    (fun _Y s hs => SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_20 s hs)
    T hV hdim hO h_step_hyp_40508 hj K f E' h_step_hyp_35208 h_step_hyp_61534 hV' h_le_hyp_68 h_eq_hyp_4800 h_eq_hyp_5752 h_le_hyp_9772

end SchemesCurvesNs70

end SchemesCurvesNs936
