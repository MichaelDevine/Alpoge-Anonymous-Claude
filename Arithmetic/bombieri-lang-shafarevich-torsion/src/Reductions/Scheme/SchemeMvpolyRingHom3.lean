import Mathlib
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeSheafList50

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem mvpoly_lem_69 (k : Type u) [Field k] (n : ℕ) :
    Algebra.Smooth k (MvPolynomial (ULift.{u} (Fin n)) k) :=
  ⟨inferInstance, inferInstance⟩

private theorem mvpoly_ring_hom_lem_24 (k : Type u) [Field k] (n : ℕ) :
    RingHom.Smooth (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k)) :=
  RingHom.smooth_algebraMap.mpr (mvpoly_lem_69 k n)

private theorem scheme_mvpoly_lem_4 (k : Type u) [Field k] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv ≫
        schemeDef_189 k (ULift.{u} (Fin n)) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) :=
  AffineSpace.SpecIso_inv_over _

private theorem scheme_mvpoly_lem_19 (k : Type u) [Field k] (n : ℕ) :
    schemeDef_189 k (ULift.{u} (Fin n)) =
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) := by
  rw [← scheme_mvpoly_lem_4 k n, Iso.hom_inv_id_assoc]

theorem aux_lem_22091 : auxDef_9415.{u} := by
  intro k _ n
  have hC : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k))) :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).mpr (mvpoly_ring_hom_lem_24 k n)
  rw [scheme_mvpoly_lem_19 k n]
  infer_instance

theorem aux_lem_16507 : sheafListDef_8.{u} := by
  intro k _ n
  refine ⟨by simp, fun x => ⟨⊤, trivial, n,
    ⟨(⊤ : (schemeDef_223 k (ULift.{u} (Fin n))).Opens).ι, rfl, ?_⟩,
    fun _ => none, by simp, by simp, by simp⟩⟩
  infer_instance

end AuxNs6572
