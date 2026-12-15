import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.WittSubspace.DeductionAbsLe1782

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem zmod_eq_of_prime_lem_38 {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, h_step_hyp_36954, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have h_val_hyp_168 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have h_le_hyp_530 : n + 8 ≤ j := le_trans (le_max_right _ _) h_step_hyp_36954
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := poly_prime_dvd_lem hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have coeff_ne_zero_of_val_lem : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨coeff_ne_zero_of_val_lem⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_ne_zero_hyp_346 : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have val_fld_4070 : (N : ZMod Q) ≠ 0 := hprim.ne_zero h_ne_zero_hyp_346
  have h_step_hyp_30152 : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have h_step_hyp_2122 : n * j ∣ Q - 1 := h_step_hyp_30152 ▸ ZMod.orderOf_dvd_card_sub_one val_fld_4070
  have h_le_hyp_5894 : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) h_step_hyp_2122
  have h_le_hyp_950 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), h_step_hyp_30152⟩
  intro h_le_hyp_4876
  exact val_fld_4070 ((ZMod.natCast_eq_zero_iff N Q).mpr h_le_hyp_4876)

end

end ArtinGaloisNs1706

end Deduction
