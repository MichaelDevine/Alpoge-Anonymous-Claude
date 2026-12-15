module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

namespace Arithmetic2.V.EffectiveForm.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def matrixDetDerivDef (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma matrix_deriv_iff_of_mvpoly_poly_lem {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (matrixDetDerivDef T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, matrixDetDerivDef, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma det_deriv_iff_of_mvpoly_poly_lem {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (matrixDetDerivDef T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := matrix_deriv_iff_of_mvpoly_poly_lem T ρ x
  exact ⟨fun h v core_arithmetic_eq_lem_15176 hM => core_arithmetic_eq_lem_15176 (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176 ((key v).2 ⟨h₁, h₂⟩)⟩

theorem polynomial_rings_eq_lem_4634 : PolynomialRingsNs2248 := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (det_deriv_iff_of_mvpoly_poly_lem T ρ w).2 fun h => ?_⟩
  exact (det_deriv_iff_of_mvpoly_poly_lem T ρ x).1 hx.2 (hwx _ h)

end Arithmetic2.V.EffectiveForm.Field
