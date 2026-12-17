import Proofs.WittVector.WittMvpolySubmoduleDefs3
import Foundations.WittVector.WittMvpolyPolyEq

noncomputable section

namespace aux_sym_4781.aux_sym_8528

open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem witt_coeff_iff_of_prime_lem {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔
      WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h j hj => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h

private theorem aux_eq_lem_10025 (e : ℤ) {n : ℕ} (hn : 0 < n) :
    e.toNat % n = ((e % (n : ℤ)).toNat + (-e).toNat) % n := by
  have h := Int.toNat_of_nonneg (Int.emod_nonneg e (by omega : (n : ℤ) ≠ 0))
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h, Int.emod_add_emod]
  congr 1
  omega

private theorem aux_eq_lem_9937 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (aux_sym_6589 : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N *
      (y * h + y * c ^ P * u' * aux_sym_6589 - y * c ^ P * u' * v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem prime_lem_6 : ∀ (p : ℕ) [Fact p.Prime], wittCoeffDef_7 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have aux_sym_6589 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key aux_sym_6589 ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [witt_coeff_iff_of_prime_lem] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine aux_eq_lem_9937 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WittMvpolyNs24.witt_eq_of_coeff_lem_4 aux_sym_6589, WittMvpolyNs24.witt_eq_of_coeff_lem_4 aux_sym_6589 (_ + _),
      aux_eq_lem_10025 e (by exact_mod_cast hp), Nat.cast_pow]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel hp, ← map_pow, witt_eq_of_coeff_lem_2 aux_sym_6589]

theorem aux_decl_867 : mvpolyRingHomCoeffDef_3 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    have hw : ∑ v ∈ b.support, d v * b v = Finsupp.weight d b := by
      simp [Finsupp.weight_apply, Finsupp.sum, mul_comm]
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, hw, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    simp_rw [← Finset.prod_mul_distrib, ← mul_pow, hG]
  rw [hG', hz]
  ring

end aux_sym_4781.aux_sym_8528
