import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma abs_le_lem_1782 (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    have h5 : N ^ 5 = N ^ 4 * N := pow_succ N 4
    rw [h5]
    norm_num at h4
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : N ^ i * 2 ≤ N ^ i * N := Nat.mul_le_mul_left _ hN
    have h2 : N + 1 ≤ i * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

open Polynomial in
private lemma witt_subspace_le_of_prime_lem_52 (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have h_eq_hyp_3440 : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval h_eq_hyp_3440 n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma prime_le_lem_52 (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (h_coeff_mem_hyp_6 : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, h_eq_hyp_5318, artin_galois_eq_lem_8704⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at artin_galois_eq_lem_8704
    exact hk artin_galois_eq_lem_8704
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← artin_galois_eq_lem_8704, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp witt_subspace_prop_of_mvpoly_poly_lem_138
  have coeff_ne_zero_of_val_lem : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have h_le_hyp_11174 : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one coeff_ne_zero_of_val_lem
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at artin_galois_eq_lem_8704
    exact h_eq_hyp_5318 (artin_galois_eq_lem_8704 ▸ h_coeff_mem_hyp_6)
  have log_height_le_lem_26 : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [artin_galois_eq_lem_8704, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR h_mem_hyp_4110 => ?_, ?_⟩
  · by_cases val_fld_3994 : R = Q
    · exact val_fld_3994.le
    · rw [artin_galois_eq_lem_8704] at h_mem_hyp_4110
      rcases (Nat.Prime.dvd_mul hR).mp h_mem_hyp_4110 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) val_fld_3994
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) h_le_hyp_11174)
        omega
  · have deriv_coeff_nat_deg_le_lem_6 : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [log_height_le_lem_26, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [deriv_coeff_nat_deg_le_lem_6, sub_self]

open Polynomial in
private lemma witt_subspace_dvd_of_prime_lem_4 (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (h_step_hyp_23166 : Odd Q) (h_coeff_mem_hyp_6 : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (h_step_hyp_33878 : ℕ)
    (hΦ : (h_step_hyp_33878 : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ h_step_hyp_33878 := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel h_coeff_mem_hyp_6
  have core_arithmetic_exists_lem_828 : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h_coeff_mem_hyp_6) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at matrix_linear_eq_of_mvpoly_poly_lem_444
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow core_arithmetic_exists_lem_828.ne' (by omega)
  have log_height_abs_le_lem : (x - 1) * h_step_hyp_33878 ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at matrix_linear_eq_of_mvpoly_poly_lem_444
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at matrix_linear_eq_of_mvpoly_poly_lem_444
    exact matrix_linear_eq_of_mvpoly_poly_lem_444
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have h_step_hyp_62048 := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) h_step_hyp_23166 hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at h_step_hyp_62048
  intro hsq
  have core_arithmetic_eq_lem_15176 := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul core_arithmetic_eq_lem_15176 hsq).trans log_height_abs_le_lem
  have coeff_ne_zero_of_val_lem : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le coeff_ne_zero_of_val_lem, h_step_hyp_62048] at h3
  omega

theorem poly_prime_dvd_lem {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (h_le_hyp_7114 : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have h_step_hyp_61772 : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with h_step_hyp_9482
  have h_card_le_hyp_278 : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have h_le_hyp_11796 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := witt_subspace_le_of_prime_lem_52 (N : ℝ) n j h_le_hyp_11796 hj h_step_hyp_61772
  rw [h_card_le_hyp_278] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hb := abs_le_lem_1782 N j hN (by omega)
  have h_step_hyp_29220 : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
    have : ((j * (N + 1) + 1 : ℕ) : ℝ) < ((N ^ j : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  obtain ⟨s, hs⟩ : ∃ s, n.totient = s + 1 := ⟨n.totient - 1, by omega⟩
  have hc : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hca : (N : ℝ) + 1 ≤ (N : ℝ) ^ j - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.one_lt.le
    nlinarith
  have h_eq_hyp_322 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left h_step_hyp_29220 h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_lt_hyp_1336 : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le h_eq_hyp_322 polynomial_rings_le_of_mvpoly_poly_lem_152
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have h_mem_hyp_1876 : (j : ℤ) < Φ := by exact_mod_cast h_lt_hyp_1336
  have h_le_hyp_1718 : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set h_step_hyp_33878 : ℕ := Φ.toNat with h_step_hyp_45198
  have h_step_hyp_56906 : (h_step_hyp_33878 : ℤ) = Φ := Int.toNat_of_nonneg h_le_hyp_1718
  have h_lt_hyp_326 : j < h_step_hyp_33878 := by have := h_mem_hyp_1876; rw [← h_step_hyp_56906] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have core_arithmetic_eq_lem_7230 : ∀ Q : ℕ, Q.Prime → Q ∣ h_step_hyp_33878 → Q = j := by
    intro Q hQ h_step_hyp_19510
    have h_dvd_hyp_250 : (Q : ℤ) ∣ Φ := by rw [← h_step_hyp_56906]; exact_mod_cast h_step_hyp_19510
    have h_coeff_mem_hyp_6 := hcon Q hQ h_dvd_hyp_250
    have hmax := (prime_le_lem_52 N (n * j) Q (by omega) hk hQ h_coeff_mem_hyp_6 h_dvd_hyp_250).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp h_coeff_mem_hyp_6 with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have h_ne_hyp_28 : h_step_hyp_33878 ≠ 1 := by omega
  have h_lt_hyp_170 : j ∣ h_step_hyp_33878 := by
    have := core_arithmetic_eq_lem_7230 _ (Nat.minFac_prime h_ne_hyp_28) (Nat.minFac_dvd h_step_hyp_33878)
    rw [← this]
    exact Nat.minFac_dvd h_step_hyp_33878
  have h_dvd_hyp_50 : (j : ℤ) ∣ Φ := by rw [← h_step_hyp_56906]; exact_mod_cast h_lt_hyp_170
  have hsub := (prime_le_lem_52 N (n * j) j (by omega) hk hj (dvd_mul_left j n) h_dvd_hyp_50).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have h_step_hyp_41780 := witt_subspace_dvd_of_prime_lem_4 N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub h_step_hyp_33878 h_step_hyp_56906
  have deriv_coeff_nat_deg_le_lem_6 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : h_step_hyp_33878 ≠ 0)
    (fun {d} hd h => core_arithmetic_eq_lem_7230 d hd h)
  set L := h_step_hyp_33878.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact h_step_hyp_41780 (deriv_coeff_nat_deg_le_lem_6 ▸ pow_dvd_pow j hL)
  · have : h_step_hyp_33878 ≤ j ^ 1 := by
      rw [deriv_coeff_nat_deg_le_lem_6]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end ArtinGaloisNs1706

end Deduction
