module
public import Proofs.CoreArithmetic.MatrixLinearNs12PolySumZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

namespace CoreArithmeticNs1722

theorem zmod_eq_of_prime_lem_92 {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p)
    (h : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t) (x : ZMod p) :
    σ (ZMod.stdAddChar x) = ZMod.stdAddChar (t * x) := by
  have hx : ZMod.stdAddChar x = ZMod.stdAddChar (1 : ZMod p) ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, h, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end CoreArithmeticNs1722

theorem core_arithmetic_eq_lem_6132 : CoreArithmeticNs1722 := by
  intro p k _ σ t ht a m
  have hz := CoreArithmeticNs1722.zmod_eq_of_prime_lem_92 σ t ht
  unfold polySumZmodDef
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs with hm ha
  · simp only [map_mul, map_neg, map_inv₀, map_natCast, map_sum, map_ratCast, hz, mul_neg, mul_assoc]
  · exact map_zero σ
  · simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, map_add, map_neg, map_one, apply_ite σ,
      map_zero, hz, mul_neg, mul_assoc]

end Arithmetic2.Variants.MatrixLinearNs12
