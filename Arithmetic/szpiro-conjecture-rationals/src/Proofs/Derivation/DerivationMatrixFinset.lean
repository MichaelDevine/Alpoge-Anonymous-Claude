module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs6472

theorem aux_lem_6730 : derivationMatrixDetDef_5 := by
  intro K _ _ d s D ζ x hζ
  have hN : d.factorial ≠ 0 := d.factorial_ne_zero
  have h0 : ζ ≠ 0 := fun h => zero_ne_one (by rwa [h, zero_pow hN] at hζ : (0 : K) = 1)
  have root : ∀ j, D j ζ = 0 := fun j => by
    have := congrArg (D j) hζ
    rw [Derivation.leibniz_pow, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN))).resolve_left (pow_ne_zero _ h0)
  have aux_sym_554 : ∀ j (c : Fin 3) (y : K), D j (auxDef_3566 c y) = auxDef_2744 c y * D j y := fun j c y => by
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · exact (one_mul _).symm
    · show D j (1 - y) = -1 * D j y
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, neg_one_mul]
    · show D j y⁻¹ = -(y ^ 2)⁻¹ * D j y
      rw [Derivation.leibniz_inv, smul_eq_mul, inv_pow]
  have base : ∀ (b : AuxNs323 d) j, D j (b.aux_sym_363 ζ x) = b.aux_sym_5438 ζ x (fun i j => D j (x i)) j := fun b j => by
    have shift : D j (if b.shift then 1 else 0) = 0 := by
      split_ifs
      exacts [Derivation.map_one_eq_zero _, map_zero _]
    rw [AuxNs323.aux_sym_363, AuxNs323.aux_sym_5438, map_add, shift, add_zero, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, root, aux_sym_554]
    simp only [smul_zero, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨base, fun H hH => ?_⟩
  rw [aux_sym_343, ← Matrix.det_mul_column]
  congr 2
  funext a j
  have := hH a
  rw [AuxNs323.val, Derivation.leibniz_pow, base, Matrix.of_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← pow_sub_one_mul hN]
  field_simp

end aux_sym_5167.aux_sym_10678.AuxNs6472
