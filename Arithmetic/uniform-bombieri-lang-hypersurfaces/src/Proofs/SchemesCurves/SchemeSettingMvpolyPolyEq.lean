module

public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma mvpoly_poly_eq_lem_736 {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvpolyPolyDef_560.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvpolyPolyDef_560]

private lemma schemes_curves_eq_lem_638 :
    schemesCurvesDef_608 0 = mvpolyPolyDef_254 * (mvpolyPolyDef_254 - 1) := by
  refine (mvpoly_poly_eq_lem_736 (A := schemesCurvesDef_468.K)
    (fun i => schemesCurvesDef_714 i / schemesCurvesDef_714 0)).trans ?_
  change (1 : schemesCurvesDef_468.K) / 1 * (mvpolyPolyDef_254 / 1) * (mvpolyPolyDef_254 / 1 - 1 / 1) = _
  ring

private lemma schemes_curves_eq_zero_of_supp_lem (h_zmod_eq_hyp_14 : IsIdealExistsPred40)
    (y : mvpolyPolySchemeDef_2) (hy : y ∈ idealSchemeDef_44.support)
    (s : mvpolyPolySchemeDef_2.presheaf.stalk y)
    (hs : algebraMap (mvpolyPolySchemeDef_2.presheaf.stalk y) mvpolyPolySchemeDef_2.functionField s =
      schemesCurvesDef_108) :
    (mvpolyPolySchemeDef_2.residue y).hom s * ((mvpolyPolySchemeDef_2.residue y).hom s - 1) = 0 := by
  have h_step_hyp_260 : y ∈ coreArithmeticDef_2152 0 := (schemes_curves_mem_lem_234 y).1.2 ⟨s, hs⟩
  obtain ⟨h, h_mem_hyp_2074, h_step_hyp_46676⟩ := h_zmod_eq_hyp_14 0
  have hh : h ∈ idealSchemeDef_44.ideal (schemesCurvesDef_322 0) := by
    rw [h_mem_hyp_2074]
    exact Ideal.subset_span rfl
  have witt_subspace_eq_zero_lem_174 := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := schemesCurvesDef_322 0) h_step_hyp_260).1 hy
  have h_eq_hyp_2426 : ¬ IsUnit (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) y h_step_hyp_260 h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 witt_subspace_eq_zero_lem_174 h hh
      ((Scheme.mem_basicOpen mvpolyPolySchemeDef_2 h y h_step_hyp_260).2 hu)
  have hg : mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 0) y h_step_hyp_260 h = s * (s - 1) := by
    apply IsFractionRing.injective (mvpolyPolySchemeDef_2.presheaf.stalk y)
      mvpolyPolySchemeDef_2.functionField
    rw [h_step_hyp_46676, schemes_curves_eq_lem_638, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (mvpolyPolySchemeDef_2.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_eq_hyp_2426)

theorem schemes_curves_eq_zero_lem_22 : IsSuppNeZeroPred := by
  intro h_zmod_eq_hyp_14 F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (schemesCurvesDef_468.X.residue P.pt).hom s *
      ((schemesCurvesDef_468.X.residue P.pt).hom s - 1) = 0 :=
    schemes_curves_eq_zero_of_supp_lem h_zmod_eq_hyp_14 P.pt hmem s hs
  have zmodDef_48 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at zmodDef_48
  rcases mul_eq_zero.1 zmodDef_48 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end Arithmetic2.V.SchemeSetting
