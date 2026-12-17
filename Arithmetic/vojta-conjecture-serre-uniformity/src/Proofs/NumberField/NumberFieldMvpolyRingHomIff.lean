import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly123
import Proofs.NumberField.NumberFieldCoprimeExpEq

namespace aux_sym_5167.AuxNs4750
open NumberField
open AuxNs5932 (aux_sym_4014)

namespace AuxNs1906

theorem log_iff_lem_4 (z : ℤ) (k : ℕ) : aux_sym_4157.ht (z : ℚ) ≤ k * Real.log 2 ↔ |z| ≤ 2 ^ k := by
  rw [E.AuxNs377.aux_eq_lem_9136, Rat.num_intCast, Rat.den_intCast, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity), ← Int.natCast_natAbs]
  norm_cast
  exact ⟨fun h => (le_max_left _ _).trans h, fun h => max_le h Nat.one_le_two_pow⟩

theorem aux_le_lem_2789 {X Y H : ℝ} {a b c : ℕ} (hX : 0 ≤ X) (hY : X + 15 = Y) (hH : 0 ≤ H) (hab : a ≤ b) (hbc : b + 1 ≤ c) :
    X ^ a * (1 + H) + X ^ b ≤ Y ^ c * (H + 1) * Real.log 2 := by
  have h1 : X ^ b ≤ Y ^ b := pow_le_pow_left₀ hX (by linarith) b
  have h2 : X ^ a ≤ Y ^ b := (pow_le_pow_left₀ hX (by linarith) a).trans (pow_le_pow_right₀ (by linarith) hab)
  have h3 : Y ^ (b + 1) ≤ Y ^ c := pow_le_pow_right₀ (by linarith) hbc
  have h0 : 0 ≤ Y ^ b := (pow_nonneg hX b).trans h1
  have h4 : 4 * Y ^ b ≤ Y ^ c := le_trans (by rw [pow_succ]; nlinarith) h3
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_right h4 (show 0 ≤ H + 1 by linarith))
    (show 1 / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + H by linarith), mul_nonneg h0 hH]

end AuxNs1906

open AuxNs1906 in
theorem aux_lem_27689 : AuxNs1906 := by
  intro hS δ H g n f hf h_step_40749 hgn z hz j
  have h := hS 1 δ g n ℚ (algebraMap ℚ aux_sym_4014) (MvPolynomial.map (Int.castRingHom ℚ) f) H ∅ (Module.finrank_self ℚ)
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom aux_sym_4014)]) hgn
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((log_iff_lem_4 _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (fun j => (z j : ℚ))
    (by rw [MvPolynomial.eval_map]
        exact (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) z f).symm.trans (by rw [hz, map_zero]))
    (fun v _ j => intCast_mem (v.valuation ℚ).integer (z j)) j
  rw [← log_iff_lem_4]
  have hab : 2 * 10 ^ 9 * 1 ≤ 4 * 10 ^ 16 * 1 := by norm_num
  have hbc : 4 * 10 ^ 16 * 1 + 1 ≤ 45 * 10 ^ 15 := by norm_num
  generalize 2 * 10 ^ 9 * 1 = a at h hab
  generalize 4 * 10 ^ 16 * 1 = b at h hab hbc
  generalize 45 * 10 ^ 15 = c at hbc ⊢
  simp only [NumberField.discr_rat, Finset.sum_empty, Nat.cast_one, mul_one, Int.cast_one, abs_one, Real.log_one,
    add_zero] at h
  push_cast
  exact h.trans (aux_le_lem_2789 (by positivity) (by ring) (Nat.cast_nonneg H) hab hbc)

end aux_sym_5167.AuxNs4750
