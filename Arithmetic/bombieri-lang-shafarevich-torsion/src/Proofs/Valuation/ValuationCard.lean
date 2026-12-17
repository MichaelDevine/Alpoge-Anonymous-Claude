import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Valuation.ValuationDerivationMatrixMem

set_option autoImplicit false
namespace AuxNs2186.AuxNs993
open aux_sym_9017 aux_sym_10583 AuxNs5267.aux_sym_2504.J Set

theorem aux_sym_3283 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) : AuxNs2186.auxDef_9132 := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨aux_sym_3389, aux_sym_9404, u, i, d, hu⟩ aux_sym_2110 un aux_sym_1573 le
  obtain ⟨o, -, -, up, -⟩ := aux_sym_1466 k K fg σ O u i d
  obtain ⟨aux_sym_6643, aux_sym_2072, -⟩ := aux_sym_2234 k K fg σ z D f O _ o.2 aux_sym_2110
  obtain ⟨g1, g2⟩ := aux_sym_7617 aux_sym_7649 aux_sym_9242 aux_sym_1508 aux_sym_9394 f aux_sym_3389 (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu aux_sym_6643 aux_sym_1573
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 aux_sym_3389
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (aux_sym_9404 j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ aux_sym_3389) (pow_ne_zero _ aux_sym_6643)
  have aux_sym_7789 : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : AuxNs2909 O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, aux_sym_4428⟩ := aux_sym_6199 aux_sym_7649 aux_sym_1508 f (up π un) p
    have aux_sym_8177 := drop o.2 (aux_sym_4428 i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ aux_sym_7789, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (aux_sym_7980 D (Function.update u i π)) := by
      simpa using ((aux_sym_9394 k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, aux_sym_2110.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), aux_sym_2698 f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (aux_sym_7980 D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl aux_sym_8177)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ aux_sym_7789] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end AuxNs2186.AuxNs993
