import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqBij
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

variable (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)

def abs_exists_lem_108 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) :
    (t : ℕ) → (s.toSchemesCurvesNs174.IsAbsEqPred4 t).Opens
  | 0 => U₀
  | t + 1 => s.toSchemesCurvesNs174.schemesCurvesDef_78 t ⁻¹ᵁ abs_exists_lem_108 U₀ t

@[simp]
theorem schemes_curves_eq_lem_2886 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) :
    abs_exists_lem_108 T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem schemes_curves_eq_lem_2694 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1) =
      s.toSchemesCurvesNs174.schemesCurvesDef_78 t ⁻¹ᵁ abs_exists_lem_108 T j hj I₀ E₀ s U₀ t := rfl

def schemeDef_168 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    (↑(abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(abs_exists_lem_108 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toSchemesCurvesNs174.schemesCurvesDef_78 t ∣_ abs_exists_lem_108 T j hj I₀ E₀ s U₀ t

theorem schemes_curves_eq_lem_3302 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    schemeDef_168 T j hj I₀ E₀ s U₀ t ≫ (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toSchemesCurvesNs174.schemesCurvesDef_78 t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toSchemesCurvesNs174.schemesCurvesDef_78 t)
    (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t)

theorem closed_prop_lem_44 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))) (t : ℕ) :
    IsClosed ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ n : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toSchemesCurvesNs174.schemesCurvesDef_78 n ⁻¹ᵁ
              (⟨(abs_exists_lem_108 T j hj I₀ E₀ s U₀ n : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 n))ᶜ, hV⟩ :
                (s.toSchemesCurvesNs174.IsAbsEqPred4 n).Opens)) : (s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)).Opens) :
            Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have complex_analytic_eq_lem_858 : IsOpen ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp complex_analytic_eq_lem_858

theorem schemes_curves_prop_lem_792 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (t : ℕ) (ht : t ≤ s.toSchemesCurvesNs174.length) :
    AlgebraicGeometry.Smooth ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemesCurvesDef_454 t) := by
  have : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 t) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hV s t ht
  infer_instance

theorem supp_subset_lem_46 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (_hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (t : ℕ) (ht : t < s.toSchemesCurvesNs174.length) :
    (((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      IsIdealAbsIdealIffPred2 ((s.ideal t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toSchemesCurvesNs174.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toSchemesCurvesNs174.center t).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t)) := hy1
  have hc : (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι.base y ∈ IsIdealAbsIdealIffPred2 (s.ideal t) T.mult :=
    s.prop_fld_1038 t ht hy2
  have h_step_hyp_30152 : (T.mult : ℕ∞) ≤
      idealIdealDef_62 (s.ideal t) ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hc
  refine (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 ?_
  rw [schemes_curves_eq_of_ideal_scheme_lem_672]
  exact h_step_hyp_30152

theorem schemes_curves_eq_lem_1210 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (t : ℕ) (ht : t < s.toSchemesCurvesNs174.length) :
    SchemesCurvesBaseNs2 ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemesCurvesDef_454 t)
      ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.schemesCurvesDef_454 t) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hV s t (le_of_lt ht)
  have h_step_hyp_29334 : SchemesCurvesBaseNs2 (s.schemesCurvesDef_454 t) (s.toSchemesCurvesNs174.center t) (s.boundary t) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact s.schemes_curves_subset_lem t ht
  exact schemes_curves_eq_of_ideal_lem_254 (s.schemesCurvesDef_454 t) (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι
    (s.toSchemesCurvesNs174.center t) (s.boundary t) h_step_hyp_29334

theorem schemes_curves_eq_lem_1482 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hV : (idealDef_18 T j hj I₀ E₀).CoreArithmeticModelNs) (t : ℕ) (ht : t < s.toSchemesCurvesNs174.length) :
    List.map (fun D => D.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (idealIdealSchemeDef_4 (schemeDef_168 T j hj I₀ E₀ s U₀ t)
            ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [idealIdealSchemeDef_24 (schemeDef_168 T j hj I₀ E₀ s U₀ t)
            ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (t + 1)) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toSchemesCurvesNs174.IsAbsEqPred4 (t + 1)) := inferInstance
  have hex : (idealIdealSchemeDef_24 (s.toSchemesCurvesNs174.schemesCurvesDef_78 t) (s.toSchemesCurvesNs174.center t)).comap
        (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι =
      idealIdealSchemeDef_24 (schemeDef_168 T j hj I₀ E₀ s U₀ t)
        ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) :=
    schemes_curves_dvd_of_ideal_scheme_lem_2 (s.toSchemesCurvesNs174.schemesCurvesDef_78 t) (s.toSchemesCurvesNs174.center t)
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toSchemesCurvesNs174.IsAbsEqPred4 t).IdealSheafData,
      (idealIdealSchemeDef_4 (s.toSchemesCurvesNs174.schemesCurvesDef_78 t) (s.toSchemesCurvesNs174.center t) D).comap
          (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι =
        idealIdealSchemeDef_4 (schemeDef_168 T j hj I₀ E₀ s U₀ t)
          ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    schemes_curves_dvd_of_ideal_scheme_lem_4 (s.toSchemesCurvesNs174.schemesCurvesDef_78 t) (s.toSchemesCurvesNs174.center t) D
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t)
  rw [s.prop_fld_34 t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section h_step_hyp_8500

variable (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})

def schemeDef_126 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    (↑(abs_exists_lem_108 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t :=
  (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t

theorem schemes_curves_eq_lem_2010 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t := rfl

theorem closed_prop_lem_36 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_prop_of_scheme_lem_38 (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t)
      (closed_prop_lem_44 T j hj I₀ E₀ s U₀ hU t)
  have h_eq_hyp_2418 : AlgebraicGeometry.IsClosedImmersion (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) :=
    closed_prop_of_ideal_lem hres hno T j hj I₀ E₀ s hpr t
  rw [schemes_curves_eq_lem_2010]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι h_eq_hyp_2418

theorem schemes_curves_eq_lem_218 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t =
      schemeDef_168 T j hj I₀ E₀ s U₀ t ≫ schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t
  have h2 := schemes_curves_eq_lem_3302 T j hj I₀ E₀ s U₀ t
  have e1 : schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [schemes_curves_eq_lem_2010]
    exact Category.assoc _ _ _
  have e2 : (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toSchemesCurvesNs174.schemesCurvesDef_78 t ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have matrix_linear_eq_lem_9940 : (abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toSchemesCurvesNs174.schemesCurvesDef_78 t ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t) =
      ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toSchemesCurvesNs174.schemesCurvesDef_78 t) ≫
        idealDef_80 hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have matrix_linear_eq_lem_662 : ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toSchemesCurvesNs174.schemesCurvesDef_78 t) ≫
        idealDef_80 hres hno T j hj I₀ E₀ s hpr t =
      (schemeDef_168 T j hj I₀ E₀ s U₀ t ≫ (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) ≫
        idealDef_80 hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have matrix_linear_eq_lem_8308 : (schemeDef_168 T j hj I₀ E₀ s U₀ t ≫ (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) ≫
        idealDef_80 hres hno T j hj I₀ E₀ s hpr t =
      schemeDef_168 T j hj I₀ E₀ s U₀ t ≫ schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [schemes_curves_eq_lem_2010]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_662.trans matrix_linear_eq_lem_8308)))

theorem schemes_curves_eq_lem_710 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (t : ℕ) :
    schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemesCurvesDef_454 t := by
  have h1 : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toSchemesCurvesNs174.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀ :=
    schemes_curves_eq_lem_394 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toSchemesCurvesNs174.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) ≫ T.schemesCurvesDef_52 = s.schemesCurvesDef_454 t :=
    (Category.assoc (s.toSchemesCurvesNs174.schemesCurvesDef_52 t) (schemesCurvesDef_640 T j hj I₀ E₀) T.schemesCurvesDef_52).trans
      (SchemesCurvesNs590.schemes_curves_eq_lem_2644 s t).symm
  have h3 : (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
      (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.schemesCurvesDef_52 = s.schemesCurvesDef_454 t := by
    rw [h1]
    exact h2
  have key : idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
      schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t = s.schemesCurvesDef_454 t :=
    (Category.assoc (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) T.schemesCurvesDef_52).symm.trans h3
  have e1 : schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t =
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          schemesCurvesDef_194 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [schemes_curves_eq_lem_2010]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem scheme_eq_of_closed_lem_20 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))) (t : ℕ)
    (ht : t < s.toSchemesCurvesNs174.length) :
    Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length = s.toSchemesCurvesNs174.length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2298, SchemesCurvesNs430.schemes_curves_eq_lem_852]
  have h_lt_hyp_1672 : t < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length := by
    rw [hlen]; exact ht
  have h_norm_le_hyp_118 : t + 1 ≤ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length := h_lt_hyp_1672
  have : AlgebraicGeometry.IsNoetherian
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    schemes_curves_prop_of_closed_supp_lem_2 (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr (t + 1) h_norm_le_hyp_118
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have det_exists_lem_30 : Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      idealIdealSchemeDef_4 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
        ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)) :=
    schemes_curves_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t h_lt_hyp_1672
  have h := scheme_eq_of_ideal_closed_lem
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toSchemesCurvesNs174.schemesCurvesDef_78 t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t)
      (schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t)
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t) (closed_prop_lem_44 T j hj I₀ E₀ s U₀ hU t) det_exists_lem_30
  rw [schemes_curves_eq_lem_2010, schemes_curves_eq_lem_2010, schemes_curves_eq_lem_2694]
  exact h

private theorem supp_le_lem_50 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) :
    ∀ t : ℕ, t ≤ s.toSchemesCurvesNs174.length →
      (((s.ideal t).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) ⊆
        ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toSchemesCurvesNs174.length := hn
      have h1 := s.supp_subset_lem_10 n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toSchemesCurvesNs174.schemesCurvesDef_78 n).base x ∈
          (((s.ideal n).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 n))) := h1 hx
      exact h2 hx1

private theorem supp_subset_lem_16 (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (t : ℕ) (ht : t < s.toSchemesCurvesNs174.length) :
    (((s.toSchemesCurvesNs174.center t).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) ⊆
      ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := by
  intro x hx
  have h1 : x ∈ IsIdealAbsIdealIffPred2 (s.ideal t) T.mult := s.prop_fld_1038 t ht hx
  have h2 : x ∈ IsIdealAbsIdealIffPred2 (s.ideal t) 1 :=
    schemes_curves_subset_of_ideal_lem (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (supp_iff_of_ideal_lem_2 _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) := h3
  exact supp_le_lem_50 T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem schemes_curves_eq_of_ideal_scheme_lem_384 {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (matrix_eq_zero_lem_168 : idealSchemeIdealDef_14 ι J = Z) :
    idealSchemeIdealDef_14 (ι ≫ emb) J = idealSchemeIdealDef_14 emb Z := by
  subst matrix_eq_zero_lem_168
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem schemes_curves_eq_of_closed_supp_lem_14 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (U₀ : (s.toSchemesCurvesNs174.IsAbsEqPred4 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0))) ⊆
      (U₀ : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 0)))
    (t : ℕ) (ht : t < s.toSchemesCurvesNs174.length) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).center t =
      idealSchemeIdealDef_14 (schemeDef_126 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι) := by
  have polynomial_rings_eq_lem_148 : IsClosed ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) :=
    closed_prop_lem_44 T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.closed_prop_of_scheme_lem_38 _ polynomial_rings_eq_lem_148
  have hsub : (((s.toSchemesCurvesNs174.center t).support : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) ⊆
      ((abs_exists_lem_108 T j hj I₀ E₀ s U₀ t : Set ↥(s.toSchemesCurvesNs174.IsAbsEqPred4 t))) :=
    supp_subset_lem_16 T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : idealSchemeIdealDef_14 (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι
        ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
      = s.toSchemesCurvesNs174.center t :=
    schemes_curves_eq_of_ideal_closed_lem_20 (s.toSchemesCurvesNs174.center t)
      (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t) polynomial_rings_eq_lem_148 hsub
  rw [schemes_curves_eq_of_ideal_lem_422, schemes_curves_eq_lem_2010]
  exact (schemes_curves_eq_of_ideal_scheme_lem_384 (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι
    (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
    ((s.toSchemesCurvesNs174.center t).comap (abs_exists_lem_108 T j hj I₀ E₀ s U₀ t).ι)
    (s.toSchemesCurvesNs174.center t) h1).symm

end h_step_hyp_8500

end SchemesCurvesNs70

end SchemesCurvesNs936

end
