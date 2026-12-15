import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves532
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_662 (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem schemes_curves_le_of_ideal_scheme_lem_4 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (hd : d.SchemesCurvesNs808 p I m E) (hI : ∀ x : ↥X, idealIdealDef_62 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), idealIdealDef_62 (d.idealAbsDef_8 I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [SchemesCurvesNs430.schemes_curves_eq_lem_10]
        infer_instance
      · intro x
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130, schemes_curves_eq_of_ideal_scheme_lem_672]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨h_step_hyp_16542, h_step_hyp_16864⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := h_step_hyp_16542
      have hπ : SchemesCurvesNs742 (d.map s) (d.center s) := d.prop_fld_1030 s hs'
      have h_step_hyp_59650 : SchemesCurvesBaseNs2 (d.proj s ≫ p) (d.center s) (d.idealAbsDef_24 E s) := hd.schemes_curves_subset_lem s hs'
      have h_eq_hyp_7920 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]
        exact schemes_curves_prop_lem_546 h_step_hyp_59650 hπ
      refine ⟨h_eq_hyp_7920, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := h_eq_hyp_7920
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        schemes_curves_prop_of_scheme_lem_662 k (d.proj (s + 1) ≫ p)
      have h_ideal_le_hyp_12 : d.idealAbsDef_8 I m s ≤ (d.center s) ^ m :=
        schemes_curves_le_of_ideal_supp_lem_8 (d.proj s ≫ p) (d.center s) (d.idealAbsDef_8 I m s) (d.idealAbsDef_24 E s)
          h_step_hyp_59650 m (hd.prop_fld_1038 s hs')
      have h_zmod_eq_hyp_14 : d.idealAbsDef_8 I m (s + 1)
          = idealIdealDef_22 (d.map s) (d.center s) (d.idealAbsDef_8 I m s) m hπ h_ideal_le_hyp_12 :=
        schemes_curves_eq_of_ideal_lem_38 (d.map s) (d.center s) (d.idealAbsDef_8 I m s) m hπ h_ideal_le_hyp_12
          (d.idealAbsDef_8 I m (s + 1)) (d.schemes_curves_eq_of_ideal_scheme_lem_278 I m s (hd.schemes_curves_exists_lem_46 s hs'))
      intro x
      rw [h_zmod_eq_hyp_14]
      exact schemes_curves_le_of_ideal_scheme_lem_80 k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.idealAbsDef_24 E s) h_step_hyp_59650 hπ (d.idealAbsDef_8 I m s) m h_ideal_le_hyp_12 h_step_hyp_16864 x

theorem schemes_curves_le_of_ideal_scheme_lem_12 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : SchemesCurvesNs430 X)
    (hd : d.SchemesCurvesNs808 p I m E) (hI : ∀ x : ↥X, idealIdealDef_62 I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    idealIdealDef_62 (d.idealAbsDef_8 I m t) x ≤ (m : ℕ∞) :=
  (schemes_curves_le_of_ideal_scheme_lem_4 k p I m E d hd hI t ht).2 x

end SchemesCurvesNs936
