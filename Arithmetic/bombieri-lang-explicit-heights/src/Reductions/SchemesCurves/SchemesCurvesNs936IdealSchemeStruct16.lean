import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def IdealSchemeStruct16 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), IsIdealSchemePropPred2 p D → IsIdealSchemePropPred2 (g ≫ p) (D.comap g)

private theorem schemes_curves_eq_of_ideal_scheme_lem_58 {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    idealSchemeIdealDef_4 (I.comap g) V = (idealSchemeIdealDef_4 I U).comap f := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem schemes_curves_le_of_ideal_scheme_lem_90 {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : idealSchemeIdealDef_4 I U ≤ idealSchemeIdealDef_4 J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    idealSchemeIdealDef_4 (I.comap g) V ≤ idealSchemeIdealDef_4 (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [schemes_curves_eq_of_ideal_scheme_lem_58 g I hf,
    schemes_curves_eq_of_ideal_scheme_lem_58 g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_196 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : SchemesCurvesNs646 k p A μ H) :
    IsIdealSchemePropPred2 p H := by
  refine schemes_curves_prop_of_ideal_lem_132 H ?_
  intro x
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := h x
  rcases h_mem_hyp_3830 with ⟨-, htop⟩ | ⟨n, c, j, h_le_hyp_1604, -⟩
  · obtain ⟨U', m, h_eq_hyp_1782, h_step_hyp_53028, -, ⟨c'⟩⟩ := schemes_curves_exists_of_scheme_lem_24 p x U hxU
    exact ⟨U', h_eq_hyp_1782, m, c', Or.inl (schemes_curves_eq_of_ideal_scheme_lem_806 H h_step_hyp_53028 htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, h_le_hyp_1604⟩⟩

theorem SchemesCurvesNs646.schemes_curves_prop_of_ideal_supp_lem_64 {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : SchemesCurvesNs646 k p A μ H) (hμ : 1 ≤ μ)
    (h_step_hyp_63328 : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : SchemesCurvesNs632 (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ idealSchemeIdealDef_4 (H.comap g) V = c.mvpolyPolyIdealDef_54 {j}) :
    SchemesCurvesNs646 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, val_fld_5230⟩ := h_step_hyp_63328 y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mp hy
    obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := h (g.base y)
    have hle : idealSchemeIdealDef_4 H U ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p A μ) U := by
      rcases h_mem_hyp_3830 with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, h_le_hyp_1604, matrix_eq_lem_588⟩
      · exact absurd hx (supp_prop_of_ideal_scheme_lem_2 H U htop _ hxU)
      · rw [h_le_hyp_1604]
        exact matrix_eq_lem_588
    have h_mem_hyp_606 : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', h_step_hyp_21732, h_mem_hyp_3384, h_step_hyp_21966⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens h_mem_hyp_606
    have h_le_hyp_8312 : V' ≤ V := le_trans h_step_hyp_21966 inf_le_left
    have h_le_hyp_10690 : V' ≤ g ⁻¹ᵁ U := le_trans h_step_hyp_21966 inf_le_right
    have heq : idealSchemeIdealDef_4 (H.comap g) V' = (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j} :=
      schemes_curves_eq_of_ideal_lem_314 h_le_hyp_8312 c (H.comap g) {j} val_fld_5230
    refine ⟨V', h_step_hyp_21732, h_mem_hyp_3384, Or.inr ⟨n, c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312, j, heq, ?_⟩⟩
    have hgoal : (c.core_arithmetic_prop_of_inj_lem h_le_hyp_8312).mvpolyPolyIdealDef_54 {j} ≤
        idealSchemeIdealDef_4 (idealIdealDef_2 k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, schemes_curves_eq_of_ideal_scheme_lem_538 k p g A μ]
      exact schemes_curves_le_of_ideal_scheme_lem_90 g hle V' h_le_hyp_10690
    exact hgoal
  · have h_step_hyp_44176 : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, h_step_hyp_28078, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, h_step_hyp_44176⟩ : Y.Opens) from hy)
    refine ⟨V, h_step_hyp_28078, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [schemes_curves_eq_of_ideal_scheme_lem_246 k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.supp_subset_of_ideal_lem hμ hz2
      have h_step_hyp_11988 : z ∈ (H.comap g).support := (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mpr hz3
      exact (hVW hzV) h_step_hyp_11988
    · refine (SchemesCurvesNs936.supp_mem_of_ideal_scheme_lem_16 _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_144 {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (log_height_le_lem_26 : IdealSchemeStruct16.{u})
    (hH : IsIdealSchemePropPred2 p H)
    (h : SchemesCurvesNs646 k p A μ H) (hμ : 1 ≤ μ) :
    SchemesCurvesNs646 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine SchemesCurvesNs646.schemes_curves_prop_of_ideal_supp_lem_64 g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    schemes_curves_exists_of_ideal_supp_lem_2 (g ≫ p) (H.comap g)
      (log_height_le_lem_26 k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem schemes_curves_prop_lem_1566
    (log_height_le_lem_26 : IdealSchemeStruct16.{u}) : SchemesCurvesNs384.IdealSchemeStruct52.{u} := by
  intro k hk core_arithmetic_exists_lem_758 P p mvpoly_poly_submodule_exists_lem_6 hfp Y g hsg hfg A μ hμ H hH
  exact SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_144 g log_height_le_lem_26
    (SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_196 hH) hH hμ

end SchemesCurvesNs936

end
