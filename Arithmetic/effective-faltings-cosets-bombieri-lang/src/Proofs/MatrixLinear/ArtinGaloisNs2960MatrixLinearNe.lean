module
public import Proofs.ArtinGalois.ArtinGaloisNs2960ArtinGaloisNs2150

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

theorem matrix_linear_ne_zero_lem_202 : MatrixDetProdStruct := by
  intro K _ _ d s D ζ x hζ
  have hN : d.factorial ≠ 0 := d.factorial_ne_zero
  have h0 : ζ ≠ 0 := fun h => zero_ne_one (by rwa [h, zero_pow hN] at hζ : (0 : K) = 1)
  have root : ∀ j, D j ζ = 0 := fun j => by
    have := congrArg (D j) hζ
    rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN))).resolve_left (pow_ne_zero _ h0)
  have matrix_linear_le_of_mvpoly_poly_lem_2 : ∀ j (c : Fin 3) (y : K), D j (linearRecurrenceDef_50 c y) = linearRecurrenceDef_34 c y * D j y := fun j c y => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact (one_mul _).symm
    · show D j (1 - y) = -1 * D j y
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, neg_one_mul]
    · show D j y⁻¹ = -(y ^ 2)⁻¹ * D j y
      rw [Derivation.leibniz_inv, smul_eq_mul, inv_pow]
  have base : ∀ (b : LinearRecurrenceSymbolsNs d) j, D j (b.ArtinGaloisStruct12 ζ x) = b.deriv_sum_eq_lem_42 ζ x (fun i j => D j (x i)) j := fun b j => by
    have shift : D j (if b.shift then 1 else 0) = 0 := by
      split_ifs
      exacts [Derivation.map_one_eq_zero _, map_zero _]
    rw [LinearRecurrenceSymbolsNs.ArtinGaloisStruct12, LinearRecurrenceSymbolsNs.deriv_sum_eq_lem_42, map_add, shift, add_zero, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, root, matrix_linear_le_of_mvpoly_poly_lem_2]
    simp only [smul_zero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨base, fun H hH => ?_⟩
  rw [matrixDetDerivDef, ← Matrix.det_mul_column]
  congr 2
  funext a j
  have := hH a
  rw [LinearRecurrenceSymbolsNs.val, Derivation.leibniz_pow, base, Matrix.of_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← pow_sub_one_mul hN]
  field_simp

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
