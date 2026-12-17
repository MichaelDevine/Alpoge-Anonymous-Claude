import Mathlib

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84.SubmoduleLinIndepNs2

open Module
open scoped TensorProduct

theorem of_submodule_lin_indep_lem_2 {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra R S'] [IsScalarTower R R' S'] {κ : Type}
    (b : Basis κ R S) (φ : S →ₐ[R] S') (hli : LinearIndependent R' (φ ∘ b))
    (aux_sym_2720 : Submodule.span R' (Set.range (φ ∘ b)) = ⊤) [Algebra.Smooth R S] : Algebra.Smooth R' S' := by
  let ψ : R' ⊗[R] S →ₐ[R'] S' :=
    Algebra.TensorProduct.lift (Algebra.ofId R' S') φ (fun _ _ => Commute.all _ _)
  let b' : Basis κ R' S' := Basis.mk hli (aux_sym_2720 ▸ le_rfl)
  let aux_sym_3823 : Basis κ R' (R' ⊗[R] S) := Algebra.TensorProduct.basis R' b
  have hψ : ∀ i, ψ (aux_sym_3823 i) = b' i := by
    intro i
    simp [ψ, aux_sym_3823, b', Algebra.TensorProduct.basis_apply]
  have aux_sym_8385 : ψ.toLinearMap = (aux_sym_3823.equiv b' (Equiv.refl κ)).toLinearMap :=
    aux_sym_3823.ext fun i => by simp [hψ]
  have hbij : Function.Bijective ψ := by
    have h : (ψ : R' ⊗[R] S → S') = aux_sym_3823.equiv b' (Equiv.refl κ) := by
      funext x
      exact LinearMap.congr_fun aux_sym_8385 x
    rw [h]
    exact (aux_sym_3823.equiv b' (Equiv.refl κ)).bijective
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective ψ hbij)

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs84.SubmoduleLinIndepNs2
