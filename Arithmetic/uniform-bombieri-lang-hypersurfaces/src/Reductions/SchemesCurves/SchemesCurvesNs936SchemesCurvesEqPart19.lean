import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves70
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

variable {A B C : Scheme.{u}}

theorem schemes_curves_eq_of_ideal_lem_70 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (J : B.IdealSheafData) :
    ((J.comap γ).comap W.ι).comap (schemeDef_276 γ W h).inv = J.comap (schemesCurvesDef_70 γ W h).ι := by
  simp [← schemes_curves_eq_lem_4008 γ W h]

theorem schemes_curves_eq_lem_498 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (S : Set ↥B) :
    (schemeDef_276 γ W h).inv.base ⁻¹' (W.ι.base ⁻¹' (γ.base ⁻¹' S))
      = (schemesCurvesDef_70 γ W h).ι.base ⁻¹' S := by
  ext x
  simp [← schemes_curves_eq_lem_4008 γ W h]

theorem schemes_curves_eq_lem_2456 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (schemesCurvesDef_70 γ W h).ι ≫ f = (schemeDef_276 γ W h).inv ≫ W.ι ≫ γ ≫ f :=
  (schemes_curves_eq_lem_1280 γ W h f).symm

theorem schemes_curves_mem_of_ideal_surj_lem
    (hopen : ∀ (k : Type u) [Field k], IdealSchemeIdealStruct k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : SchemesCurvesNs308.SchemesCurvesNs964 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_eq_hyp_6184 : SchemesCurvesNs130 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      SchemesCurvesNs130 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := schemes_curves_exists_of_surj_lem_4 g hg x
  refine ⟨schemesCurvesDef_70 g U hU, hxU, ?_⟩
  have hres := h_eq_hyp_6184.core_arithmetic_prop_of_inj_lem (hopen k) U
  have matrix_linear_mem_lem_1702 := SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_200 (schemeDef_276 g U hU).symm
    (schemes_curves_eq_lem_2456 g U hU p) hres
  simp only [Iso.symm_hom, schemes_curves_eq_of_ideal_lem_70, schemes_curves_eq_lem_498] at matrix_linear_mem_lem_1702
  exact matrix_linear_mem_lem_1702

def IdealSchemeStruct60 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
    (∀ x : ↥W, ∃ V : W.Opens, x ∈ V ∧
      SchemesCurvesNs130 V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι)) →
    SchemesCurvesNs130 W p N μ Mem Z

theorem schemes_curves_prop_of_ideal_surj_lem_14
    (hopen : ∀ (k : Type u) [Field k], IdealSchemeIdealStruct k)
    (h_step_hyp_4224 : IdealSchemeStruct60.{u})
    (k : Type u) [Field k] (W W' : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : SchemesCurvesNs308.SchemesCurvesNs964 g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (h_eq_hyp_6184 : SchemesCurvesNs130 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g)) :
    SchemesCurvesNs130 W p N μ Mem Z :=
  h_step_hyp_4224 k W p N μ Mem Z
    (fun x => schemes_curves_mem_of_ideal_surj_lem hopen p g hg N μ Mem Z h_eq_hyp_6184 x)

end SchemesCurvesNs936
