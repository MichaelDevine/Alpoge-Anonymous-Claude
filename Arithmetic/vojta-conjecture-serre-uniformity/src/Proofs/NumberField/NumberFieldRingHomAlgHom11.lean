module
public import Proofs.Polynomial.PolyRingHomAlgHomMem3
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq33

@[expose] public section

namespace AuxNs3019

private theorem of_number_field_ring_hom_lem_14 {F : Type} [Field F] [NumberField F]
    (ι : AlgebraicClosure F →+* ℂ) (x : AlgebraicClosure F) : IsAlgebraic ℚ (ι x) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom ι.toRatAlgHom

private theorem eq_of_number_field_ring_hom_lem {F : Type} [Field F] [NumberField F]
    (ι : AlgebraicClosure F →+* ℂ) (φ : ℂ →+* ℂ) (x : AlgebraicClosure F) :
    ∃ y, ι y = φ (ι x) :=
  RingHom.mem_range.mp
    (aux_lem_1235 ι ((of_number_field_ring_hom_lem_14 ι x).algHom φ.toRatAlgHom))

theorem alg_hom_eq_of_number_field_ring_hom_lem {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hι : ι.comp (algebraMap F _) = σ) (τ : ℂ ≃+* ℂ)
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) :
    ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x, ι (g x) = τ (ι x) := by
  choose f hf using eq_of_number_field_ring_hom_lem ι (τ : ℂ →+* ℂ)
  choose f' hf' using eq_of_number_field_ring_hom_lem ι (τ.symm : ℂ →+* ℂ)
  have hinj := ι.injective
  let g : AlgebraicClosure F ≃+* AlgebraicClosure F :=
    { toFun := f
      invFun := f'
      left_inv := fun x => hinj (by rw [hf', hf]; simp)
      right_inv := fun x => hinj (by rw [hf, hf']; simp)
      map_mul' := fun x y => hinj (by simp [hf])
      map_add' := fun x y => hinj (by simp [hf]) }
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun a => hinj ?_, fun x => hf x⟩
  have h1 := RingHom.congr_fun hι a
  have h2 := RingHom.congr_fun hτ a
  simp only [RingHom.comp_apply] at h1 h2
  change ι (f _) = _
  rw [hf, h1]
  exact h2

end AuxNs3019
