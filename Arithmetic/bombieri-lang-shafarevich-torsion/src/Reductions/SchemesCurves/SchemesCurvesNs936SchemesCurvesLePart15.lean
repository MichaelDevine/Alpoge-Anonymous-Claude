import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_le_lem_98 {R S : Type*} [CommRing R] [CommRing S] [IsReduced S]
    (f : R →+* S) : (RingHom.ker f).radical ≤ RingHom.ker f := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  rw [RingHom.mem_ker]
  exact IsNilpotent.eq_zero ⟨n, hn⟩

theorem schemes_curves_eq_lem_1328 : IdealSuppSchemeStruct4.{u} := by
  intro k integrable_deriv_eq_of_cont_lem X p Z ism J hsub
  have h_step_hyp_11550 : ∀ x : ↥Z.subscheme, _root_.IsReduced ↑(Z.subscheme.presheaf.stalk x) := by
    intro x
    have := schemes_curves_prop_of_scheme_lem_120 (Z.subschemeι ≫ p) x
    infer_instance
  have h_step_hyp_26672 : AlgebraicGeometry.IsReduced Z.subscheme :=
    isReduced_of_isReduced_stalk Z.subscheme
  have hcomp : ∀ U : Z.subscheme.Opens,
      _root_.IsReduced ↑(Z.subscheme.presheaf.obj (Opposite.op U)) :=
    fun U => AlgebraicGeometry.IsReduced.component_reduced U
  have h_step_hyp_40510 : ∀ U : X.affineOpens, (Z.ideal U).radical ≤ Z.ideal U := by
    intro U
    rw [← Z.ker_subschemeι_app U]
    exact schemes_curves_le_lem_98 _
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsub
  have h_lt_hyp_794 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := by
    apply (Scheme.IdealSheafData.gc J Z.support).mp
    exact hle
  rw [Scheme.IdealSheafData.vanishingIdeal_support] at h_lt_hyp_794
  have h_integral_hyp_2 : Z.radical ≤ Z := by
    rw [Scheme.IdealSheafData.le_def]
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    exact h_step_hyp_40510 U
  exact le_trans h_lt_hyp_794 h_integral_hyp_2

end SchemesCurvesNs936
