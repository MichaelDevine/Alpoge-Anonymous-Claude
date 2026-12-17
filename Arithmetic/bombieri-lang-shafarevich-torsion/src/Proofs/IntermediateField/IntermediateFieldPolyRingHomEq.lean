import Proofs.Galois.GaloisMatrixTrace2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs451
open aux_sym_9716 Polynomial
open aux_sym_9078.aux_sym_7320 (AuxStruct297)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem eq_of_ring_hom_complex_lem_16 (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem aux_eq_lem_105 {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [eq_of_ring_hom_complex_lem_16, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AuxStruct297} (hK : ∀ x : K, e x ∈ k) (σ : aux_sym_4831 k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := aux_eq_lem_105 e (by rw [eq_of_ring_hom_complex_lem_16]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := aux_eq_lem_105 e (by rw [eq_of_ring_hom_complex_lem_16]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := aux_eq_lem_105 e (by simp [eq_of_ring_hom_complex_lem_16])
  map_add' x y := aux_eq_lem_105 e (by simp [eq_of_ring_hom_complex_lem_16])
  commutes' c := aux_eq_lem_105 e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem eq_of_intermediate_field_lem_17 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AuxStruct297} (hK : ∀ x : K, e x ∈ k) (σ : aux_sym_4831 k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AuxStruct297} (hK : ∀ x : K, e x ∈ k) :
    aux_sym_4831 k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => aux_eq_lem_105 e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, eq_of_intermediate_field_lem_17, eq_of_intermediate_field_lem_17, eq_of_intermediate_field_lem_17]
    exact aux_eq_lem_105 e (by rw [eq_of_ring_hom_complex_lem_16, eq_of_ring_hom_complex_lem_16]; rfl)

theorem eq_of_intermediate_field_lem_7 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AuxStruct297} (hK : ∀ x : K, e x ∈ k) (σ : aux_sym_4831 k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := eq_of_ring_hom_complex_lem_16 e _ _

end aux_sym_9716.P.AuxNs451
