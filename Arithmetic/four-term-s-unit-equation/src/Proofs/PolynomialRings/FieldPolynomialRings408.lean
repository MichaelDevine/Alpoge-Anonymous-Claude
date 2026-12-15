module
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial

namespace PolynomialRingsNs2248

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def polynomialRingsDef_408 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem matrix_det_eq_of_mvpoly_poly_lem_28 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (polynomialRingsDef_408 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [polynomialRingsDef_408, AlgHom.map_det]
  rfl

theorem polynomial_rings_prop_of_sum_lem_24 {F : Type} [Field F] (v a : ι → F) (core_arithmetic_eq_lem_15176 : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [core_arithmetic_eq_lem_15176 _ (Subtype.prop _)]

theorem deriv_sum_iff_of_mvpoly_poly_lem_2 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (polynomialRingsDef_408 T ρ) ≠ 0 := by
  rw [matrix_det_eq_of_mvpoly_poly_lem_28]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h diff_det_eq_of_matrix_lem_6
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have h_step_hyp_43026 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have core_arithmetic_eq_lem_15176 := h v h_step_hyp_43026 fun i hi => by
      rw [polynomial_rings_prop_of_sum_lem_24 T v _ h_step_hyp_43026]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun core_arithmetic_eq_lem_15176 l.1
    simpa [v, l.2] using this
  · intro diff_det_eq_of_matrix_lem_6 v h_step_hyp_43026 core_arithmetic_eq_lem_15176
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := core_arithmetic_eq_lem_15176 i.1 i.2
      rw [polynomial_rings_prop_of_sum_lem_24 T v _ h_step_hyp_43026] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 hu
    funext l
    by_cases hl : l ∈ T
    · exact h_step_hyp_43026 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end PolynomialRingsNs2248

open PolynomialRingsNs2248 in
theorem polynomial_rings_eq_lem_4634 : PolynomialRingsNs2248 := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (deriv_sum_iff_of_mvpoly_poly_lem_2 T ρ w).mpr fun h => ?_⟩
  exact (deriv_sum_iff_of_mvpoly_poly_lem_2 T ρ x).mp hx.2 (hwx _ h)

end Arithmetic2.V.EffectiveForm.Field
