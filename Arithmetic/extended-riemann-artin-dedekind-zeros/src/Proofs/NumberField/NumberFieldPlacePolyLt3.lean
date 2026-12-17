import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma aux_lt_lem_968 (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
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
private lemma eval_le_of_prime_lem (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have h_step_19525 : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval h_step_19525 n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma prime_le_of_eval_lem (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (h_step_17065 : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, h_step_30683, aux_sym_9143⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at aux_sym_9143
    exact hk aux_sym_9143
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have aux_sym_5102 : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← aux_sym_9143, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp aux_sym_5102
  have aux_sym_8036 : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have h_step_40041 : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one aux_sym_8036
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at aux_sym_9143
    exact h_step_30683 (aux_sym_9143 ▸ h_step_17065)
  have aux_sym_2075 : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [aux_sym_9143, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR h_step_52766 => ?_, ?_⟩
  · by_cases aux_sym_6679 : R = Q
    · exact aux_sym_6679.le
    · rw [aux_sym_9143] at h_step_52766
      rcases (Nat.Prime.dvd_mul hR).mp h_step_52766 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) aux_sym_6679
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) h_step_40041)
        omega
  · have aux_sym_5406 : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [aux_sym_2075, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [aux_sym_5406, sub_self]

open Polynomial in
private lemma of_prime_eval_lem (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (h_step_20509 : Odd Q) (h_step_17065 : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (h_step_29852 : ℕ)
    (hΦ : (h_step_29852 : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ h_step_29852 := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel h_step_17065
  have aux_sym_6653 : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h_step_17065) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have aux_sym_8159 := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at aux_sym_8159
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow aux_sym_6653.ne' (by omega)
  have aux_sym_1276 : (x - 1) * h_step_29852 ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at aux_sym_8159
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at aux_sym_8159
    exact aux_sym_8159
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have h_step_54927 := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) h_step_20509 hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at h_step_54927
  intro hsq
  have aux_sym_6589 := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul aux_sym_6589 hsq).trans aux_sym_1276
  have aux_sym_8036 : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le aux_sym_8036, h_step_54927] at h3
  omega

theorem poly_prime_exists_lem_2 {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (h_step_25489 : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have h_step_54661 : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with h_step_8332
  have h_step_33633 : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have h_step_42370 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have aux_sym_8976 := eval_le_of_prime_lem (N : ℝ) n j h_step_42370 hj h_step_54661
  rw [h_step_33633] at aux_sym_8976
  have hb := aux_lt_lem_968 N j hN (by omega)
  have h_step_25814 : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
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
  have h_step_2030 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left h_step_25814 h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have h_step_32938 : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le h_step_2030 aux_sym_8976
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have h_step_23682 : (j : ℤ) < Φ := by exact_mod_cast h_step_32938
  have h_step_6450 : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set h_step_29852 : ℕ := Φ.toNat with h_step_39912
  have h_step_50368 : (h_step_29852 : ℤ) = Φ := Int.toNat_of_nonneg h_step_6450
  have h_step_8356 : j < h_step_29852 := by have := h_step_23682; rw [← h_step_50368] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have aux_sym_3246 : ∀ Q : ℕ, Q.Prime → Q ∣ h_step_29852 → Q = j := by
    intro Q hQ h_step_17269
    have h_step_53551 : (Q : ℤ) ∣ Φ := by rw [← h_step_50368]; exact_mod_cast h_step_17269
    have h_step_17065 := hcon Q hQ h_step_53551
    have hmax := (prime_le_of_eval_lem N (n * j) Q (by omega) hk hQ h_step_17065 h_step_53551).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp h_step_17065 with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have h_step_3686 : h_step_29852 ≠ 1 := by omega
  have h_step_4516 : j ∣ h_step_29852 := by
    have := aux_sym_3246 _ (Nat.minFac_prime h_step_3686) (Nat.minFac_dvd h_step_29852)
    rw [← this]
    exact Nat.minFac_dvd h_step_29852
  have h_step_11968 : (j : ℤ) ∣ Φ := by rw [← h_step_50368]; exact_mod_cast h_step_4516
  have hsub := (prime_le_of_eval_lem N (n * j) j (by omega) hk hj (dvd_mul_left j n) h_step_11968).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have h_step_36865 := of_prime_eval_lem N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub h_step_29852 h_step_50368
  have aux_sym_5406 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : h_step_29852 ≠ 0)
    (fun {d} hd h => aux_sym_3246 d hd h)
  set L := h_step_29852.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact h_step_36865 (aux_sym_5406 ▸ pow_dvd_pow j hL)
  · have : h_step_29852 ≤ j ^ 1 := by
      rw [aux_sym_5406]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end AuxNs3766

end AuxNs288
