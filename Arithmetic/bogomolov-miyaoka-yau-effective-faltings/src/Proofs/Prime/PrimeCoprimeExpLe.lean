import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

noncomputable section

namespace aux_sym_5167.AuxNs436

open aux_sym_5167.V aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934
open Fintype (card)

namespace AuxNs33

lemma le_of_prime_lem_3 {q : ℕ} [Fact q.Prime] (x : ℚ) (h : ¬q ∣ x.den) : padicNorm q x ≤ 1 := by
  rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
  exact padicNorm.of_int _

lemma aux_lem_29187 {q : ℕ} (hq : q.Prime) (x : ℚ) :
    ∃ r : ℚ, padicNorm q (x - r) ≤ 1 ∧ ∀ q' : ℕ, q'.Prime → q' ≠ q → padicNorm q' r ≤ 1 := by
  haveI := Fact.mk hq
  obtain ⟨e, he⟩ : ∃ e, e = x.den.factorization q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x.den / q ^ e := ⟨_, rfl⟩
  have hqb : Nat.Coprime q b := by rw [hb, he]; exact Nat.coprime_ordCompl hq x.den_ne_zero
  have h_step_22107 : ¬q ∣ b := (Nat.Prime.coprime_iff_not_dvd hq).1 hqb
  have hcop : Nat.Coprime b (q ^ e) := (Nat.Coprime.pow_left e hqb).symm
  have hmul : q ^ e * b = x.den := by rw [hb, he]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have h_step_20222 := Nat.gcd_eq_gcd_ab b (q ^ e)
  rw [hcop.gcd_eq_one, Nat.cast_one] at h_step_20222
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ, Q = ((q ^ e : ℕ) : ℚ) := ⟨_, rfl⟩
  have h_step_17208 : Q ≠ 0 := by rw [hQ]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero)
  have aux_sym_989 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => h_step_22107 (h ▸ dvd_zero q)
  have h_step_35968 : (b : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) + Q * (Nat.gcdB b (q ^ e) : ℚ) = 1 := by
    rw [hQ]; exact_mod_cast h_step_20222.symm
  refine ⟨(x.num : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) / Q, ?_, fun q' hq' aux_sym_8036 => ?_⟩
  · have hx : x - (x.num : ℚ) * (Nat.gcdA b (q ^ e) : ℚ) / Q = (x.num : ℚ) * (Nat.gcdB b (q ^ e) : ℚ) / b := by
      have hden : (x.den : ℚ) = Q * b := by rw [hQ, ← Nat.cast_mul, hmul]
      have hx0 : x = (x.num : ℚ) / (Q * b) := by rw [← hden]; exact (Rat.num_div_den x).symm
      obtain ⟨n, hn⟩ : ∃ n : ℤ, n = x.num := ⟨_, rfl⟩
      rw [← hn] at hx0 ⊢
      rw [hx0, div_sub_div _ _ (mul_ne_zero h_step_17208 aux_sym_989) h_step_17208, div_eq_div_iff (mul_ne_zero (mul_ne_zero h_step_17208 aux_sym_989) h_step_17208) aux_sym_989]
      linear_combination (-(n : ℚ) * Q * b) * h_step_35968
    rw [hx, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h_step_22107, div_one]
    have := padicNorm.of_int (p := q) (x.num * Nat.gcdB b (q ^ e))
    push_cast at this
    exact this
  · haveI := Fact.mk hq'
    have hnd : ¬q' ∣ q ^ e := fun h => aux_sym_8036 ((Nat.prime_dvd_prime_iff_eq hq' hq).1 (hq'.dvd_of_dvd_pow h))
    rw [hQ, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    have := padicNorm.of_int (p := q') (x.num * Nat.gcdA b (q ^ e))
    push_cast at this
    exact this

lemma aux_lem_6982 {Φ τ : Type} [Fintype Φ] [Fintype τ] (Λ : ℝ) (f : Φ → ℚ) (m : Φ → τ → ℚ)
    (ρ : Nat.Primes → τ → ℚ) (hm : ∀ φ a, |(m φ a : ℝ)| ≤ Real.exp Λ)
    (h_step_33031 : ∀ (q : Nat.Primes) φ a, padicNorm q (m φ a - padicValRat q (f φ) * ρ q a) ≤ 1)
    (h : Φ → ℚ) (hloc : ∀ w, ∃ c : τ → ℚ, ∀ φ, aux_sym_5179 w (h φ + ∑ a, c a * m φ a) ≤ bound Λ w) :
    ∃ r : τ → ℚ, (∀ φ, |((h φ + ∑ a, r a * m φ a : ℚ) : ℝ)| ≤ Real.exp (Λ + card τ)) ∧
      ∀ q : Nat.Primes, ∃ d : τ → ℚ, (∀ a, padicNorm q (d a) ≤ 1) ∧
        ∀ φ, padicNorm q (h φ + ∑ a, r a * m φ a - padicValRat q (f φ) * ∑ a, d a * ρ q a) ≤ 1 := by
  classical
  choose aux_sym_4323 h_step_19795 using hloc
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ φ, (h φ).den := ⟨_, rfl⟩
  have aux_sym_6804 : 0 < N := hN ▸ Finset.prod_pos fun φ _ => (h φ).pos
  obtain ⟨S, hSd⟩ : ∃ S : Finset Nat.Primes, S = (Finset.range (N + 1)).subtype Nat.Prime := ⟨_, rfl⟩
  have hS : ∀ q : Nat.Primes, q ∉ S → ∀ φ, padicNorm q (h φ) ≤ 1 := by
    intro q hq φ
    haveI := Fact.mk q.2
    refine le_of_prime_lem_3 _ fun hd => hq ?_
    rw [hSd]
    have h1 : (q : ℕ) ∣ N := hN ▸ hd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ φ))
    have := Nat.le_of_dvd aux_sym_6804 h1
    exact Finset.mem_subtype.2 (Finset.mem_range.2 (by omega))
  choose part hp1 hp2 using fun (q : Nat.Primes) (x : ℚ) => aux_lem_29187 q.2 x
  obtain ⟨r, hr⟩ : ∃ r : τ → ℚ, r = fun a => (∑ q ∈ S, part q (aux_sym_4323 (some q) a)) +
      round (aux_sym_4323 none a - ∑ q ∈ S, part q (aux_sym_4323 (some q) a)) := ⟨_, rfl⟩
  have hri : ∀ a, |r a - aux_sym_4323 none a| ≤ 1 := by
    intro a
    have h1 := abs_sub_round (aux_sym_4323 none a - ∑ q ∈ S, part q (aux_sym_4323 (some q) a))
    have e : r a - aux_sym_4323 none a = -((aux_sym_4323 none a - ∑ q ∈ S, part q (aux_sym_4323 (some q) a)) -
        round (aux_sym_4323 none a - ∑ q ∈ S, part q (aux_sym_4323 (some q) a))) := by rw [hr]; ring
    rw [e, abs_neg]
    linarith
  refine ⟨r, fun φ => ?_, fun q => ?_⟩
  · have h0 := h_step_19795 none φ
    simp only [aux_sym_5179, bound, Option.elim_none] at h0
    have e : h φ + ∑ a, r a * m φ a = (h φ + ∑ a, aux_sym_4323 none a * m φ a) + ∑ a, (r a - aux_sym_4323 none a) * m φ a := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    have hsum : |(((∑ a, (r a - aux_sym_4323 none a) * m φ a : ℚ)) : ℝ)| ≤ card τ * Real.exp Λ := by
      rw [Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ a, |(((r a - aux_sym_4323 none a) * m φ a : ℚ) : ℝ)| ≤ ∑ _a : τ, Real.exp Λ := Finset.sum_le_sum fun a _ => by
            rw [Rat.cast_mul, abs_mul]
            have h1 : |((r a - aux_sym_4323 none a : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hri a
            calc _ ≤ 1 * Real.exp Λ := mul_le_mul h1 (hm φ a) (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = card τ * Real.exp Λ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have aux_sym_4200 : Real.exp Λ + card τ * Real.exp Λ ≤ Real.exp (Λ + card τ) := by
      rw [Real.exp_add]
      have := Real.add_one_le_exp (card τ : ℝ)
      nlinarith [Real.exp_pos Λ]
    rw [e, Rat.cast_add]
    have a0 := abs_le.1 h0
    have a1 := abs_le.1 hsum
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · haveI := Fact.mk q.2
    obtain ⟨c0, hc0⟩ : ∃ c0 : τ → ℚ, c0 = fun a => if q ∈ S then aux_sym_4323 (some q) a else 0 := ⟨_, rfl⟩
    have hd : ∀ a, padicNorm q (r a - c0 a) ≤ 1 := by
      intro a
      have e : r a - c0 a = (∑ q' ∈ S, (part q' (aux_sym_4323 (some q') a) - if q' = q then aux_sym_4323 (some q') a else 0)) +
          (round (aux_sym_4323 none a - ∑ q ∈ S, part q (aux_sym_4323 (some q) a)) : ℚ) := by
        rw [hr, hc0, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        ring
      rw [e]
      refine padicNorm.nonarchimedean.trans (max_le (padicNorm.sum_le' (fun q' _ => ?_) zero_le_one)
        (padicNorm.of_int _))
      by_cases hq' : q' = q
      · subst hq'
        rw [if_pos rfl, ← padicNorm.neg, neg_sub]
        exact hp1 q' _
      · rw [if_neg hq', sub_zero]
        exact hp2 q' _ q q.2 fun h => hq' (Subtype.ext h.symm)
    refine ⟨fun a => r a - c0 a, hd, fun φ => ?_⟩
    have e : h φ + ∑ a, r a * m φ a - padicValRat q (f φ) * ∑ a, (r a - c0 a) * ρ q a =
        (h φ + ∑ a, c0 a * m φ a) + ∑ a, (r a - c0 a) * (m φ a - padicValRat q (f φ) * ρ q a) := by
      have h1 : ∀ a, r a * m φ a = c0 a * m φ a + (r a - c0 a) * (m φ a - padicValRat q (f φ) * ρ q a) +
          padicValRat q (f φ) * ((r a - c0 a) * ρ q a) := fun a => by ring
      rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    refine padicNorm.nonarchimedean.trans (max_le ?_ (padicNorm.sum_le' (fun a _ => ?_) zero_le_one))
    · by_cases h_step_32101 : q ∈ S
      · have h1 := h_step_19795 (some q) φ
        simp only [aux_sym_5179, bound, Option.elim_some] at h1
        rw [hc0]
        simp only [if_pos h_step_32101]
        exact_mod_cast h1
      · rw [hc0]
        simp only [if_neg h_step_32101, zero_mul, Finset.sum_const_zero, add_zero]
        exact hS q h_step_32101 φ
    · rw [padicNorm.mul]
      calc padicNorm q (r a - c0 a) * padicNorm q (m φ a - padicValRat q (f φ) * ρ q a) ≤ 1 * 1 :=
            mul_le_mul (hd a) (h_step_33031 q φ a) (padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1

end AuxNs33

theorem aux_lem_5879 : AuxNs33 := by
  intro Φ κ τ _ _ _ E Λ f m h hP hloc
  obtain ⟨hm, hq⟩ := hP
  choose ρ h_step_28124 hρ h_step_33031 using hq
  choose r hr using fun k => AuxNs33.aux_lem_6982 Λ f m ρ hm h_step_33031 (fun φ => h φ k) (hloc k)
  choose d hd aux_sym_1515 using fun k q => (hr k).2 q
  refine ⟨r, fun φ x => ?_, fun q => ⟨Sum.elim (fun k => ∑ a, d k q a * ρ q a) (ρ q), fun h_step_49614 => ?_,
    fun x => ?_, fun φ x => ?_⟩⟩
  · rcases x with k | a
    · exact (hr k).1 φ
    · exact (hm φ a).trans (Real.exp_le_exp.2 (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · funext x
    rcases x with k | a
    · simp [h_step_28124 q h_step_49614]
    · simp [h_step_28124 q h_step_49614]
  · rcases x with k | a
    · haveI := Fact.mk q.2
      show padicNorm q (∑ a, d k q a * ρ q a) ≤ ((q : ℕ) : ℚ)
      refine padicNorm.sum_le' (fun a _ => ?_) (Nat.cast_nonneg _)
      rw [padicNorm.mul]
      calc padicNorm q (d k q a) * padicNorm q (ρ q a) ≤ 1 * ((q : ℕ) : ℚ) :=
            mul_le_mul (hd k q a) (hρ q a) (padicNorm.nonneg _) zero_le_one
        _ = _ := one_mul _
    · exact hρ q a
  · rcases x with k | a
    · exact aux_sym_1515 k q φ
    · exact h_step_33031 q φ a

end aux_sym_5167.AuxNs436
