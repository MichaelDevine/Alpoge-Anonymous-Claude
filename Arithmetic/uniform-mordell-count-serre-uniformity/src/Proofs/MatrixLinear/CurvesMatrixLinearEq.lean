module
public import Proofs.PolynomialRings.CurvesMatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Arithmetic2.V

private lemma matrix_linear_eq_zero_lem_688 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) : z.val 0 = 0 := by
  rw [CoreArithmeticNs62.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma witt_subspace_eq_zero_lem_178 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) : z.val 1 = 1 := by
  rw [CoreArithmeticNs62.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma matrix_linear_eq_lem_4102 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [CoreArithmeticNs62.val, CoreArithmeticNs62.val, CoreArithmeticNs62.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma witt_subspace_ne_zero_lem_68 {L F : Type} [Field L] [Field F] (z : CoreArithmeticNs62 L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, matrix_linear_eq_zero_lem_688, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← matrix_linear_eq_lem_4102 z ha hi, mul_inv_cancel₀ h0, witt_subspace_eq_zero_lem_178]
    exact eq_inv_of_mul_eq_one_right hmul

theorem matrix_linear_eq_lem_13840 : IsMatrixDetProdMemPred := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      matrix_linear_eq_lem_4102 z ((hA i).2.2 i) (hA i).2.1,
      witt_subspace_ne_zero_lem_68 z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have witt_subspace_eq_zero_lem_174 : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, witt_subspace_eq_zero_lem_174, matrix_linear_eq_zero_lem_688, zero_div]

end Corollaries.Curves
