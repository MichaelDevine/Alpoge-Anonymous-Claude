import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart29
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs634

variable {k : Type u} [Field k]

def IsSuppAbsIffPred (D : SchemesCurvesNs634.{u} k) : Set ↥D.matrix_linear_exists_of_lin_indep_matrix_lem :=
  {x : ↥D.matrix_linear_exists_of_lin_indep_matrix_lem | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.matrix_linear_exists_of_lin_indep_matrix_lem)}

theorem supp_iff_lem_68 (D : SchemesCurvesNs634.{u} k) (x : ↥D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    x ∈ D.IsSuppAbsIffPred ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.matrix_linear_exists_of_lin_indep_matrix_lem) :=
  Iff.rfl

end SchemesCurvesNs634

theorem supp_iff_of_ideal_scheme_lem_14 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace SchemesCurvesNs634

variable {k : Type u} [Field k]

theorem schemes_curves_eq_of_scheme_lem_842 (D : SchemesCurvesNs634.{u} k) {A : Scheme.{u}} (e : A ≅ D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    (D.convex_measure_le_lem_14 e).IsSuppAbsIffPred = e.hom.base ⁻¹' D.IsSuppAbsIffPred := by
  ext x
  constructor
  · rintro ⟨J, matrix_eq_zero_lem_168, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 matrix_eq_zero_lem_168
    exact ⟨K, hK, (supp_iff_of_ideal_scheme_lem_14 e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (supp_iff_of_ideal_scheme_lem_14 e.hom K x).2 hx⟩

end SchemesCurvesNs634

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem schemes_curves_eq_lem_3286 (s : SchemesCurvesDataNs p I m E) (i : ℕ) :
    (s.log_exp_le_of_norm_lem_12 i).IsSuppAbsIffPred = s.schemesCurvesDef_138.IsSuppIffPred i := by
  ext x
  refine Iff.trans (SchemesCurvesNs634.supp_iff_lem_68 (s.log_exp_le_of_norm_lem_12 i) x) ?_
  exact (SchemesCurvesNs590.supp_iff_lem_58 s.schemesCurvesDef_138 i x).symm

end SchemesCurvesDataNs

structure SuppStruct12 {k : Type u} [Field k] (μ : ℕ) (D : SchemesCurvesNs634.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.matrix_linear_exists_of_lin_indep_matrix_lem).Nonempty
  cert : SchemesCurvesNs542 D.matrix_linear_exists_of_lin_indep_matrix_lem D.schemesCurvesDef_52 D.ideal μ D.IsSuppAbsIffPred D.center

theorem schemes_curves_eq_lem_2616 {k : Type u} [Field k] (hT : IdealSuppSchemeStruct6.{u}) (μ : ℕ) :
    IsIdealSchemeEqPred2 (fun D : SchemesCurvesNs634.{u} k => SuppStruct12 μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (supp_iff_of_ideal_scheme_lem_14 e.hom D.center (e.inv.base x)).2 hmem
  · have h_eq_hyp_6184 := SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_388 hT e hD.cert
    rw [SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_842]
    exact h_eq_hyp_6184

namespace SchemesCurvesDataNs

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem supp_lt_lem_12 (s : SchemesCurvesDataNs p I m E) (μ : ℕ)
    (hs : ∀ i < s.toSchemesCurvesNs430.length, SuppStruct12 μ (s.log_exp_le_of_norm_lem_12 i)) :
    (∀ i < s.schemesCurvesDef_138.length,
        (↑(s.schemesCurvesDef_138.center i).support : Set ↥(s.schemesCurvesDef_138.IsAbsEqPred4 i)).Nonempty) ∧
      (∀ i < s.schemesCurvesDef_138.length,
        SchemesCurvesNs542 (s.schemesCurvesDef_138.IsAbsEqPred4 i) (s.schemesCurvesDef_138.schemesCurvesDef_454 i) (s.schemesCurvesDef_138.ideal i) μ
          (s.schemesCurvesDef_138.IsSuppIffPred i) (s.schemesCurvesDef_138.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toSchemesCurvesNs430.length := by
      rw [← s.schemes_curves_eq_lem_2562]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toSchemesCurvesNs430.length := by
      rw [← s.schemes_curves_eq_lem_2562]; exact hi
    have h := (hs i hi').cert
    rw [s.schemes_curves_eq_lem_3286 i] at h
    rw [schemes_curves_eq_lem_432]
    exact h

end SchemesCurvesDataNs

end SchemesCurvesNs936

end
