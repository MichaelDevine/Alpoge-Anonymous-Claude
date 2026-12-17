module

public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.NumberField.NumberFieldPlaceIdealEq9
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_4157

private theorem complex_dist_eq_of_ring_hom_lem_2 {F : Type} [Field F] [CharZero F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ)
    (hφ : ∀ x, φ (τ x) = starRingEnd ℂ (φ x)) (x y : F) :
    ((dist (φ x) (φ y) : ℝ) : ℂ) ^ 2 = φ ((x - y) * τ (x - y)) := by
  rw [map_mul, hφ, Complex.mul_conj, Complex.normSq_eq_norm_sq, map_sub, dist_eq_norm]
  push_cast
  rfl

theorem aux_lem_24777 : auxDef_8202 := by
  intro aux_sym_8683 F _ _ τ φ hφ b x y hx hy ⟨t, hdist⟩
  refine ⟨t, (aux_sym_8683 F t (2 * b + 1)).2 ?_, hdist⟩
  have hsq : (t : F) ^ 2 = (x - y) * τ (x - y) := by
    apply φ.injective
    rw [← complex_dist_eq_of_ring_hom_lem_2 τ φ hφ, hdist, map_pow, map_ratCast]
    push_cast
    rfl
  have aux_sym_5406 := AuxNs3019.aux_eq_lem_12976 (t : F) 2
  have hmul := AuxNs3019.aux_sym_8418 (x - y) (τ (x - y))
  have hsub := AuxNs3019.log_le_lem_657 x y
  rw [hsq, Nat.cast_ofNat] at aux_sym_5406
  rw [aux_sym_6345 F τ] at hmul
  have aux_sym_5417 := Real.log_two_lt_d9
  push_cast
  linarith

end AuxNs3019.AuxNs1893
