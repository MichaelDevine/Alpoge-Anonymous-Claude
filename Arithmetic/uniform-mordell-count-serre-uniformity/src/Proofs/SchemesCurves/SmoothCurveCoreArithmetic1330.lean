import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs476

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev coreArithmeticDef_1330 : Spec (.of ↥(convex_measure_eq_lem_122 R φ ⊔ convex_measure_eq_lem_122 R φ⁻¹)) ⟶ Spec (.of (convex_measure_eq_lem_122 R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := convex_measure_eq_lem_122 R φ) (b := convex_measure_eq_lem_122 R φ⁻¹))).toRingHom

abbrev schemesCurvesDef_832 : Spec (.of ↥(convex_measure_eq_lem_122 R φ ⊔ convex_measure_eq_lem_122 R φ⁻¹)) ⟶ Spec (.of (convex_measure_eq_lem_122 R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := convex_measure_eq_lem_122 R φ) (b := convex_measure_eq_lem_122 R φ⁻¹))).toRingHom

theorem schemes_curves_prop_lem_1422 (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem convex_measure_mem_lem_62 : coreArithmeticDef_1330 R φ ≫ spec (algebraMap R (convex_measure_eq_lem_122 R φ)) =
    schemesCurvesDef_832 R φ ≫ spec (algebraMap R (convex_measure_eq_lem_122 R φ⁻¹)) :=
  schemes_curves_prop_lem_1422 R _ _

theorem logDef [IsOpenImmersion (coreArithmeticDef_1330 R φ)] [IsOpenImmersion (schemesCurvesDef_832 R φ)] : Nonempty (CoreArithmeticNs3992 R φ) := by
  have ha : IsOpenImmersion (pushout.inl (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)
    t := pushout.desc (spec (algebraMap R (convex_measure_eq_lem_122 R φ))) (spec (algebraMap R (convex_measure_eq_lem_122 R φ⁻¹)))
      (convex_measure_mem_lem_62 R φ)
    a := pushout.inl (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)
    b := pushout.inr (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)
    val_fld_5124 := ha
    val_fld_4572 := hb
    cover := ?_
    abs_le_lem_908 := pushout.inl_desc _ _ _
    prop_fld_1838 := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, IsMvpolyPolyMvpolyLePred2, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨coreArithmeticDef_1330 R φ IsMvpolyPolyMvpolyLePred2, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h IsMvpolyPolyMvpolyLePred2) (colimit.w (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨IsMvpolyPolyMvpolyLePred2, rfl⟩
    · exact Or.inr ⟨IsMvpolyPolyMvpolyLePred2, rfl⟩
  · refine IsOpenImmersion.isPullback (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, artin_galois_mem_lem_526, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (coreArithmeticDef_1330 R φ) (schemesCurvesDef_832 R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at artin_galois_mem_lem_526 fj
        cases artin_galois_mem_lem_526; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at artin_galois_mem_lem_526
        cases artin_galois_mem_lem_526
    · rintro ⟨y, rfl⟩
      refine ⟨coreArithmeticDef_1330 R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end SchemesCurvesNs476

theorem SchemesCurvesNs476 : IsWittSubspaceEqPred322 := by
  intro h_step_hyp_58044 R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := h_step_hyp_58044 R K φ hφ
  open Arithmetic2.SmoothCurve.SchemesCurvesNs476 in exact logDef R φ

end Arithmetic2.SmoothCurve
