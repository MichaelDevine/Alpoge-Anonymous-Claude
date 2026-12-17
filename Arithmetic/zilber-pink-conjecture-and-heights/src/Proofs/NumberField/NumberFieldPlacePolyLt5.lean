import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.NumberField.NumberFieldPlacePolyLt3

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section

theorem zmod_prime_lt_lem {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, h_step_32628, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have h_step_27973 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have h_step_1909 : n + 8 ≤ j := le_trans (le_max_right _ _) h_step_32628
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := poly_prime_exists_lem_2 hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have aux_sym_8036 : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨aux_sym_8036⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have aux_sym_5102 : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp aux_sym_5102
  have h_step_10408 : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have aux_sym_6804 : (N : ZMod Q) ≠ 0 := hprim.ne_zero h_step_10408
  have h_step_26621 : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have h_step_1832 : n * j ∣ Q - 1 := h_step_26621 ▸ ZMod.orderOf_dvd_card_sub_one aux_sym_6804
  have h_step_21208 : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) h_step_1832
  have h_step_3397 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), h_step_26621⟩
  intro h_step_17581
  exact aux_sym_6804 ((ZMod.natCast_eq_zero_iff N Q).mpr h_step_17581)

end

end AuxNs3766

end AuxNs288
