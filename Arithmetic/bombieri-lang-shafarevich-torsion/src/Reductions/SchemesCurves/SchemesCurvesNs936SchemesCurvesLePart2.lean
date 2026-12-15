import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_le_of_ideal_scheme_lem_102 {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace SchemesCurvesNs430

theorem schemes_curves_eq_of_ideal_scheme_lem_1128 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.idealAbsDef_8 I m t = d.idealAbsDef_8 I' m t := by
  induction t with
  | zero =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_1130, schemes_curves_eq_of_ideal_scheme_lem_1130, ← d.schemes_curves_eq_lem_10]
    exact h
  | succ t ih =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_1014, schemes_curves_eq_of_ideal_scheme_lem_1014, ih]

theorem schemes_curves_eq_of_ideal_scheme_lem_1082 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.idealAbsDef_24 E t = d.idealAbsDef_24 E' t := by
  induction t with
  | zero =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_462, schemes_curves_eq_of_ideal_scheme_lem_462, ← d.schemes_curves_eq_lem_10]
    exact h
  | succ t ih =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_144, schemes_curves_eq_of_ideal_scheme_lem_144, ih]

theorem schemes_curves_prop_of_ideal_scheme_lem_34 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map t) (d.center t) ^ (m - l) * B =
        (d.idealAbsDef_8 K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      idealIdealSchemeDef_24 (d.map t) (d.center t) ^ m * B = (d.idealAbsDef_8 A m t).comap (d.map t))
    (hle : d.idealAbsDef_8 K (m - l) t ^ m ≤ d.idealAbsDef_8 A m t ^ (m - l)) :
    d.idealAbsDef_8 K (m - l) (t + 1) ^ m ≤ d.idealAbsDef_8 A m (t + 1) ^ (m - l) := by
  have hKs := d.schemes_curves_eq_of_ideal_scheme_lem_278 K (m - l) t hK
  have hAs := d.schemes_curves_eq_of_ideal_scheme_lem_278 A m t hA
  have hcomap : (d.idealAbsDef_8 K (m - l) t ^ m).comap (d.map t) ≤
      (d.idealAbsDef_8 A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (h_step_hyp_53988.pow (m * (m - l))).schemes_curves_le_of_ideal_lem_114 hcomap

end SchemesCurvesNs430

theorem schemes_curves_subset_of_ideal_scheme_lem_8 (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    IsIdealAbsIdealIffPred2 A m ⊆ IsIdealAbsIdealIffPred2 K (m - l) := by
  intro x hx
  rw [schemes_curves_iff_of_ideal_lem_38] at hx
  rw [schemes_curves_iff_of_ideal_lem_38]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : idealIdealDef_62 (A ^ (m - l)) x ≤ idealIdealDef_62 (K ^ m) x := schemes_curves_le_of_ideal_lem_88 h x
  rw [schemes_curves_eq_of_ideal_scheme_lem_968 k p A (m - l) x, schemes_curves_eq_of_ideal_scheme_lem_968 k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * idealIdealDef_62 A x :=
    (schemes_curves_iff_lem_162 hml m (idealIdealDef_62 A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * idealIdealDef_62 K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * idealIdealDef_62 A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * idealIdealDef_62 K x := h1
  exact (schemes_curves_iff_lem_162 hm (m - l) (idealIdealDef_62 K x)).mp h3

theorem schemes_curves_le_of_ideal_scheme_lem_66 {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [schemes_curves_le_of_ideal_scheme_lem_102, schemes_curves_le_of_ideal_scheme_lem_102]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem supp_le_of_ideal_lem {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [schemes_curves_le_of_ideal_scheme_lem_102]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, ideal_supp_iff_lem, schemes_curves_eq_of_ideal_lem_468]
    refine sup_le ?_ ?_
    · exact (ideal_supp_iff_lem _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (ideal_supp_iff_lem _ _).mp (h (n + 1) le_rfl)

namespace SchemesCurvesNs70

variable (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)

noncomputable abbrev schemesCurvesDef_640 : (idealDef_18 T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev schemesCurvesDef_194 (t : ℕ) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.schemesCurvesDef_52

noncomputable abbrev idealDef_296 [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52]
    (l t : ℕ) : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8
    (idealAbsDef_28 T.base T.schemesCurvesDef_52 l I₀) (T.mult - l) t

theorem schemes_curves_eq_lem_394 (t : ℕ) :
    idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫ (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      schemes_curves_eq_of_closed_supp_lem_10 (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_10, h0, schemes_curves_eq_lem_2118, SchemesCurvesNs590.schemes_curves_eq_lem_120, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have mvpoly_poly_coeff_eq_lem_106 := schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t
    have h_step_hyp_11072 : s.schemesCurvesDef_78 t ≫ s.schemesCurvesDef_52 t = s.schemesCurvesDef_52 (t + 1) := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
      exact SchemesCurvesNs174.schemes_curves_eq_lem_1100 s.toSchemesCurvesNs174 (Nat.le_succ t)
    have e1 : idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (SchemesCurvesNs430.schemes_curves_eq_lem_1588 (idealDef_220 hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t ≫
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) =
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have matrix_linear_eq_lem_9940 : (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.schemesCurvesDef_78 t ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) mvpoly_poly_coeff_eq_lem_106
    have matrix_linear_eq_lem_662 : (s.schemesCurvesDef_78 t ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t) ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t =
        s.schemesCurvesDef_78 t ≫ (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have matrix_linear_eq_lem_8308 : s.schemesCurvesDef_78 t ≫ (idealDef_80 hres hno T j hj I₀ E₀ s hpr t ≫
          (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.schemesCurvesDef_78 t ≫ (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) :=
      congrArg (fun f => s.schemesCurvesDef_78 t ≫ f) ih
    have core_arithmetic_eq_lem_18972 : s.schemesCurvesDef_78 t ≫ (s.schemesCurvesDef_52 t ≫ schemesCurvesDef_640 T j hj I₀ E₀) =
        (s.schemesCurvesDef_78 t ≫ s.schemesCurvesDef_52 t) ≫ schemesCurvesDef_640 T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have h_eq_hyp_5750 : (s.schemesCurvesDef_78 t ≫ s.schemesCurvesDef_52 t) ≫ schemesCurvesDef_640 T j hj I₀ E₀ =
        s.schemesCurvesDef_52 (t + 1) ≫ schemesCurvesDef_640 T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ schemesCurvesDef_640 T j hj I₀ E₀) h_step_hyp_11072
    exact e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_662.trans (matrix_linear_eq_lem_8308.trans (core_arithmetic_eq_lem_18972.trans h_eq_hyp_5750)))))

end SchemesCurvesNs70

end SchemesCurvesNs936

end
