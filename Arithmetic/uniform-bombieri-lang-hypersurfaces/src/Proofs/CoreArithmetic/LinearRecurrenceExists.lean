import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.ArtinGalois.VArtinGaloisNs46
set_option autoImplicit false
open UniformPoints2.W Fintype in
theorem UniformPoints2.CoreArithmeticNs510.V.linear_recurrence_exists_of_abs_lem (pow : UniformBounds.ArtinGaloisStruct596) : UniformPoints2.V.MatrixAbsStruct2 := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => AbelianHeightsNs314.mono (j := 4) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.computable_eq_lem_30 .coreArithmeticDef_56)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := UniformPoints2.CoreArithmeticNs510.V.artin_galois_eq_lem_1754 pow h_step_hyp_28236 polynomial_rings_iff_lem_218.fg tb polynomial_rings_iff_lem_218.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, polynomial_rings_iff_lem_218.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι tensorPower => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι tensorPower).1, (b I A L ι tensorPower).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
