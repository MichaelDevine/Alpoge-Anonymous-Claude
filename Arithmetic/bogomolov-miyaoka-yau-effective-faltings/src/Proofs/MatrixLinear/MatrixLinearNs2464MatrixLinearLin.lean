import Mathlib

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.MatrixLinearNs2464

open Module
open scoped TensorProduct

theorem matrix_linear_prop_of_lin_indep_submodule_lem_6 {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (mvpoly_poly_submodule_exists_lem_6 : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (mvpoly_poly_submodule_exists_lem_6 ▸ le_rfl)
  let mvpolyPolyDef_504 : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (mvpolyPolyDef_504 i) = b' i := by
    intro i
    simp [ψ, mvpolyPolyDef_504, b', Algebra.TensorProduct.basis_apply]
  have matrixLinearDef_1242 : ψ.toLinearMap = (mvpolyPolyDef_504.equiv b' (Equiv.refl κ)).toLinearMap :=
    mvpolyPolyDef_504.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = mvpolyPolyDef_504.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun matrixLinearDef_1242 x
    rw [h]
    exact (mvpolyPolyDef_504.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.SchemesCurvesNs8.MatrixLinearNs2464
