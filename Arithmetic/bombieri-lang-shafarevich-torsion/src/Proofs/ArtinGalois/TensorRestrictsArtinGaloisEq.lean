import Proofs.CoreArithmetic.TorsionPointsCoreArithmeticNs2548

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.TensorRestricts
open TorsionPoints Polynomial
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)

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

theorem artin_galois_eq_lem_1668 (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem mvpoly_poly_coeff_eventually_lem {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [artin_galois_eq_lem_1668, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AlgClosureLoc10} (hK : ∀ x : K, e x ∈ k) (σ : SchemesCurvesNs450 k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := mvpoly_poly_coeff_eventually_lem e (by rw [artin_galois_eq_lem_1668]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := mvpoly_poly_coeff_eventually_lem e (by rw [artin_galois_eq_lem_1668]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := mvpoly_poly_coeff_eventually_lem e (by simp [artin_galois_eq_lem_1668])
  map_add' x y := mvpoly_poly_coeff_eventually_lem e (by simp [artin_galois_eq_lem_1668])
  commutes' c := mvpoly_poly_coeff_eventually_lem e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem artin_galois_eq_lem_5170 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AlgClosureLoc10} (hK : ∀ x : K, e x ∈ k) (σ : SchemesCurvesNs450 k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AlgClosureLoc10} (hK : ∀ x : K, e x ∈ k) :
    SchemesCurvesNs450 k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => mvpoly_poly_coeff_eventually_lem e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, artin_galois_eq_lem_5170, artin_galois_eq_lem_5170, artin_galois_eq_lem_5170]
    exact mvpoly_poly_coeff_eventually_lem e (by rw [artin_galois_eq_lem_1668, artin_galois_eq_lem_1668]; rfl)

theorem artin_galois_eq_lem_1956 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : AlgClosureLoc10} (hK : ∀ x : K, e x ∈ k) (σ : SchemesCurvesNs450 k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := artin_galois_eq_lem_1668 e _ _

end TorsionPoints.P.TensorRestricts
