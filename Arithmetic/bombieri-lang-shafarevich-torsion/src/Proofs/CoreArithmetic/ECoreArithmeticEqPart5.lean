import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.CoreArithmetic.PolynomialRingsNs1298CardAbsProd
set_option autoImplicit false

namespace ProjectiveVarieties.E
open PolynomialRingsNs1298

theorem core_arithmetic_eq_lem_9160 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsSumNeZeroPred32 := fun _ e => by
  have ad := fun {f g} a b => ((e.val_fld_2690 f g).2 a b).1
  have mu := fun {f g} a b => ((e.val_fld_2690 f g).2 a b).2.1
  have core_arithmetic_eq_lem_16174 := fun {f g} a b => ((e.val_fld_2690 f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.val_fld_2690 _ _).2 i i).2.2.2
    (mu (core_arithmetic_eq_lem_16174 (ad i (.const 1)) i) (ad (mu (mu i i) (core_arithmetic_eq_lem_16174 (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v matrixLinearDef_900 o s _ core_arithmetic_eq_lem_15176
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := abelian_heights_le_lem_14 s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have polynomial_rings_lt_lem_158 : w 0 ≤ 1 := by simp
  refine ⟨fun IsNormLePred22 Λ h_eq_hyp_8910 hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun IsNormLePred22 hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.val_fld_3914 _ _ K k h _ _ _ w IsNormLePred22 fun _ => polynomial_rings_lt_lem_158).2 hw
    refine (artin_galois_le_lem_16 (core_arithmetic_eq_lem_15176 j) (fun L => (one_mul _).symm.trans_le (core_arithmetic_eq_lem_90 (Nat.cast_nonneg _) (hj (o, L) polynomial_rings_lt_lem_158))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans h_eq_hyp_8910) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.val_fld_3914 _ _ K k h _ _ _ w IsNormLePred22 fun _ => polynomial_rings_lt_lem_158).1 hw
    rw [← mul_assoc]
    refine core_arithmetic_le_of_sum_lem hw (core_arithmetic_eq_lem_15176 j) (zero_le_one.trans h_eq_hyp_8910) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact core_arithmetic_eq_lem_90 zero_le_one (((val_iff_lem_160 hw d).trans (hj (o, L) polynomial_rings_lt_lem_158)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.val_fld_3914 _ _ K k h _ _ _ w IsNormLePred22 hy).1 hw
    have one := fun u => (c1.ge.trans (val_iff_lem_160 hw d)).trans (hj u polynomial_rings_lt_lem_158)
    refine (core_arithmetic_le_of_sum_lem hw (core_arithmetic_eq_lem_15176 j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (core_arithmetic_eq_lem_90 zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (artinGaloisDef_702 (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (artinGaloisDef_702 (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [artinGaloisDef_702, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end ProjectiveVarieties.E
