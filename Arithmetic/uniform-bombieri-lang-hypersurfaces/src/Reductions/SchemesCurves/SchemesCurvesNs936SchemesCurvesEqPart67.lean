import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5
import Reductions.CoreArithmetic.SchemesCurvesNs936IdealLeSurj

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_1074 {X Y Z : Scheme.{u}} (u : X ⟶ Y) (q : Y ⟶ Z) (U : Z.Opens)
    (a : Γ(Z, U)) : ((u ≫ q).app U).hom a = (u.app (q ⁻¹ᵁ U)).hom ((q.app U).hom a) := by
  have h : (u ≫ q).app U = q.app U ≫ u.app (q ⁻¹ᵁ U) := Scheme.Hom.comp_app u q U
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem schemes_curves_le_of_ideal_scheme_lem_162 {S X : Scheme.{u}} (ι : S ⟶ X) [IsAffineHom ι]
    (L : X.IdealSheafData) (D : S.IdealSheafData)
    (h : ∀ U : X.affineOpens, Ideal.map (ι.app (U : X.Opens)).hom (L.ideal U)
        ≤ D.ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩) :
    L.comap ι ≤ D := by
  have key : ∀ (U : X.affineOpens), L.ideal U
      ≤ RingHom.ker ((D.subschemeι ≫ ι).app (U : X.Opens)).hom := by
    intro U a ha
    have h1 := h U (Ideal.mem_map_of_mem _ ha)
    have h2 : (Scheme.Hom.ker D.subschemeι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩
        = RingHom.ker (D.subschemeι.app (ι ⁻¹ᵁ (U : X.Opens))).hom := by
      rw [Scheme.Hom.ker_apply]
    rw [Scheme.IdealSheafData.ker_subschemeι] at h2
    rw [h2] at h1
    refine RingHom.mem_ker.mpr ?_
    rw [schemes_curves_eq_of_scheme_lem_1074]
    exact RingHom.mem_ker.mp h1
  have hle : L ≤ Scheme.Hom.ker (D.subschemeι ≫ ι) := by
    unfold Scheme.Hom.ker
    exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr key
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact hle

private theorem schemes_curves_le_of_ideal_lem_126 (k : Type u) [CommRing k] {T : Type u} [CommRing T]
    [Algebra k T] (r : ℕ) {I J : Ideal T} (h : I ≤ J) :
    idealAbsDef_12 k r I ≤ idealAbsDef_12 k r J := by
  induction r with
  | zero => exact h
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148]
      exact ideal_mono_prop_lem k ih

private theorem schemes_curves_eq_of_scheme_lem_1052 (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) :
    (ι.app U).hom.comp (schemeDef_282 k p U) = schemeDef_282 k (ι ≫ p) (ι ⁻¹ᵁ U) := by
  have happ : ι.appLE U (ι ⁻¹ᵁ U) le_rfl = ι.app U := Scheme.Hom.appLE_eq_app ι
  have hc : p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U) ≫ ι.appLE U (ι ⁻¹ᵁ U) le_rfl
      = (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (schemes_curves_le_of_scheme_lem_28 k (ι ≫ p) (ι ⁻¹ᵁ U)) :=
    Scheme.Hom.appLE_comp_appLE ι p ⊤ U (ι ⁻¹ᵁ U) (schemes_curves_le_of_scheme_lem_28 k p U) le_rfl
  have h_eq_hyp_5218 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U))
        ≫ ι.app U
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ≫ (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (schemes_curves_le_of_scheme_lem_28 k (ι ≫ p) (ι ⁻¹ᵁ U)) := by
    rw [Category.assoc, ← happ, hc]
  rw [scheme_eq_lem_26 k p U, scheme_eq_lem_26 k (ι ≫ p) (ι ⁻¹ᵁ U)]
  exact congrArg CommRingCat.Hom.hom h_eq_hyp_5218

private theorem schemes_curves_eq_of_scheme_lem_422 (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) (a : k) :
    (ι.app U).hom (schemeDef_282 k p U a) = schemeDef_282 k (ι ≫ p) (ι ⁻¹ᵁ U) a :=
  DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_1052 k p ι U) a

private theorem ideal_le_of_closed_lem
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) (U : X.affineOpens) :
    Ideal.map (ι.app (U : X.Opens)).hom ((idealAbsDef_16 k p ι.ker r A).ideal U)
      ≤ (idealAbsDef_28 k (ι ≫ p) r (A.comap ι)).ideal
          ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
  have hcomm : ∀ a : k,
      (ι.app (U : X.Opens)).hom
          (@algebraMap k _ _ _ (schemesCurvesDef_540 k p (U : X.Opens)) a)
        = @algebraMap k _ _ _ (schemesCurvesDef_540 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) a := by
    intro a
    have e1 : @algebraMap k _ _ _ (schemesCurvesDef_540 k p (U : X.Opens))
        = schemeDef_282 k p (U : X.Opens) :=
      schemes_curves_eq_of_scheme_lem_832 k p (U : X.Opens)
    have e2 : @algebraMap k _ _ _ (schemesCurvesDef_540 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
        = schemeDef_282 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)) :=
      schemes_curves_eq_of_scheme_lem_832 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))
    rw [e1, e2]
    exact schemes_curves_eq_of_scheme_lem_422 k p ι (U : X.Opens) a
  have h_step_hyp_15724 : ∀ (V : S.affineOpens) (e : (V : S.Opens) ≤ ι ⁻¹ᵁ (U : X.Opens)),
      Ideal.map (ι.appLE (U : X.Opens) (V : S.Opens) e).hom (A.ideal U)
        ≤ (A.comap ι).ideal V := by
    intro V e
    apply Scheme.IdealSheafData.schemes_curves_le_of_ideal_lem_146
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map (ι.app (U : X.Opens)).hom (A.ideal U)
      ≤ (A.comap ι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact h_step_hyp_15724 ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ le_rfl
  have halg := @ideal_le_of_surj_lem_6 k _ _ _ _ _
      (schemesCurvesDef_540 k p (U : X.Opens))
      (schemesCurvesDef_540 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
      (@AlgHom.mk k _ _ _ _ _ (schemesCurvesDef_540 k p (U : X.Opens))
        (schemesCurvesDef_540 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) (ι.app (U : X.Opens)).hom hcomm)
      (Scheme.Hom.app_surjective ι (U : X.Opens) U.2) _ rfl r (A.ideal U)
  rw [schemes_curves_eq_of_ideal_scheme_lem_544, Scheme.Hom.ker_apply, schemes_curves_eq_of_ideal_scheme_lem_632]
  refine le_trans halg ?_
  exact @schemes_curves_le_of_ideal_lem_126 k _ _ _ (schemesCurvesDef_540 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) r _ _
    mvpoly_poly_coeff_eq_lem_106

private theorem schemes_curves_le_of_ideal_closed_lem_2
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (idealAbsDef_16 k p ι.ker r A).comap ι
      ≤ idealAbsDef_28 k (ι ≫ p) r (A.comap ι) :=
  schemes_curves_le_of_ideal_scheme_lem_162 ι (idealAbsDef_16 k p ι.ker r A)
    (idealAbsDef_28 k (ι ≫ p) r (A.comap ι))
    (ideal_le_of_closed_lem k p ι A r)

theorem schemes_curves_le_of_ideal_closed_lem_6
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (idealAbsDef_16 k p ι.ker r A).comap ι
      ≤ idealAbsDef_28 k (ι ≫ p) r (A.comap ι) :=
  schemes_curves_le_of_ideal_closed_lem_2 k p ι A r

theorem schemes_curves_le_of_ideal_closed_lem
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) :
    (idealIdealSchemeDef_8 k p ι.ker A).comap ι ≤ idealIdealSchemeDef_22 k (ι ≫ p) (A.comap ι) := by
  have h := schemes_curves_le_of_ideal_closed_lem_6 k p ι A 1
  rwa [schemes_curves_eq_of_ideal_scheme_lem_252, schemes_curves_eq_of_ideal_scheme_lem_162] at h

end SchemesCurvesNs936
