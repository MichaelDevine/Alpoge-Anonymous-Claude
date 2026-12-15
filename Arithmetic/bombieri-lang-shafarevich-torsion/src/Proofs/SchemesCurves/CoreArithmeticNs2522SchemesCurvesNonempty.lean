import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.SchemesCurves.PolynomialRingsNs410SchemeLePred10

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem Isomorphic.schemes_curves_nonempty_lem_4 {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K} (h : Isomorphic A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    PolynomialRingsNs410.inj_eq_of_mvpoly_poly_lem (S := Set.univ) (Set.image_univ ▸ PolynomialRingsNs410.ideal_mem_of_mvpoly_poly_lem (algebraMap K AlgebraicNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg ArtinGaloisNs1088.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem schemes_curves_eq_lem_1542 : IsMatrixEqPred10 := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.schemes_curves_nonempty_lem_4.map (· ≪≫ ψ)⟩

end CoreArithmeticNs2522
