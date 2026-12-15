import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem mvpoly_poly_prop_lem_92 (k : Type u) [Field k] (n : ℕ) :
    Algebra.Smooth k (MvPolynomial (ULift.{u} (Fin n)) k) :=
  ⟨inferInstance, inferInstance⟩

private theorem mvpoly_poly_prop_lem_396 (k : Type u) [Field k] (n : ℕ) :
    RingHom.Smooth (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k)) :=
  RingHom.smooth_algebraMap.mpr (mvpoly_poly_prop_lem_92 k n)

private theorem mvpoly_poly_eq_lem_352 (k : Type u) [Field k] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv ≫
        schemesCurvesDef_584 k (ULift.{u} (Fin n)) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) :=
  AffineSpace.SpecIso_inv_over _

private theorem mvpoly_poly_eq_lem_1852 (k : Type u) [Field k] (n : ℕ) :
    schemesCurvesDef_584 k (ULift.{u} (Fin n)) =
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) := by
  rw [← mvpoly_poly_eq_lem_352 k n, Iso.hom_inv_id_assoc]

theorem mvpoly_poly_eq_lem_1770 : SchemesCurvesStruct202.{u} := by
  intro k _ n
  have hC : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k))) :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).mpr (mvpoly_poly_prop_lem_396 k n)
  rw [mvpoly_poly_eq_lem_1852 k n]
  infer_instance

theorem schemes_curves_eq_lem_2028 : IdealStruct58.{u} := by
  intro k _ n
  refine ⟨by simp, fun x => ⟨⊤, trivial, n,
    ⟨(⊤ : (schemeDef_222 k (ULift.{u} (Fin n))).Opens).ι, rfl, ?_⟩,
    fun _ => none, by simp, by simp, by simp⟩⟩
  infer_instance

end SchemesCurvesNs936
