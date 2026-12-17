module
public import Proofs.Polynomial.PolyMatrixRingHom6

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

namespace AuxNs2947

theorem zmod_eq_lem_237 {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* ℂ) (t : ZMod p)
    (h : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t) (x : ZMod p) :
    σ (ZMod.stdAddChar x) = ZMod.stdAddChar (t * x) := by
  have hx : ZMod.stdAddChar x = ZMod.stdAddChar (1 : ZMod p) ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx, map_pow, h, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

end AuxNs2947

theorem aux_lem_7910 : AuxNs2947 := by
  intro p k _ σ t ht a m
  have hz := AuxNs2947.zmod_eq_lem_237 σ t ht
  unfold polyZmodPrimeDef
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  split_ifs with hm ha
  · simp only [map_mul, map_neg, map_inv₀, map_natCast, map_sum, map_ratCast, hz, mul_neg, mul_assoc]
  · exact map_zero σ
  · simp only [map_mul, map_inv₀, map_pow, map_natCast, map_sum, map_add, map_neg, map_one, apply_ite σ,
      map_zero, hz, mul_neg, mul_assoc]

end aux_sym_5167.AuxNs105.aux_sym_66
