import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936AbsLe2268
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936Irred16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_closed_scheme_lem_30 {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem schemes_curves_le_of_ideal_scheme_lem_106 {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem schemes_curves_le_of_ideal_closed_lem_4 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (det_exists_lem_30 : SchemesCurvesNs420 τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    idealIdealDef_62 (I.map τ) x ≤ 1 := by
  refine le_trans (schemes_curves_le_of_ideal_lem_88 (schemes_curves_le_of_ideal_scheme_lem_106 τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := schemes_curves_prop_of_closed_scheme_lem_30 p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      schemes_curves_exists_of_ideal_supp_lem_4 p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.mvpolyPolyIdealDef_54 S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have h_step_hyp_46074 : c.mvpolyPolyIdealDef_54 (∅ : Finset (Fin m))
          = (⊥ : (schemeDef_144 k m).IdealSheafData).comap c.map := by
        rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, schemes_curves_eq_lem_3544]
      have h_supp_subset_hyp_28 : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', h_step_hyp_46074, supp_eq_of_ideal_scheme_lem_34]
          simp [Scheme.IdealSheafData.support_bot]
        rw [supp_eq_of_ideal_scheme_lem_34] at h1
        exact h1
      have h_poly_hyp_52 : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine det_exists_lem_30 _ h_poly_hyp_52 ?_
      have polynomial_rings_eq_lem_148 := schemes_curves_eq_of_closed_irred_lem_4 (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← polynomial_rings_eq_lem_148]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => h_supp_subset_hyp_28 hy.2
    · exact schemes_curves_le_of_ideal_lem_62 p hU c S j hj τ.ker hD x hxU
  · have h0 : idealIdealDef_62 τ.ker x = 0 := (supp_iff_of_ideal_lem_4 τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem schemes_curves_lt_of_closed_scheme_lem {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (det_exists_lem_30 : SchemesCurvesNs420 τ.ker) :
    schemeSchemeDef_8 X < schemeSchemeDef_8 X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    schemes_curves_lt_of_scheme_lem_20 p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have h_eq_hyp_2418 : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine schemes_curves_lt_of_closed_scheme_lem_2 X' X (Set.range ⇑τ.base) h_eq_hyp_2418.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin h_eq_hyp_2418.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact det_exists_lem_30 C hC (hsub.trans τ.range_subset_ker_support)

end SchemesCurvesNs936
