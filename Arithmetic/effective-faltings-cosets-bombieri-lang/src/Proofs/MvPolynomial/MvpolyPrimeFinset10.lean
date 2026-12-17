module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs5030

open Finset

private lemma mvpoly_eval_lem_21 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x y : Fin n → ℤ) (h : ∀ i, q ∣ x i - y i) :
    q ∣ MvPolynomial.eval x F - MvPolynomial.eval y F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, add_sub_add_comm]
    exact dvd_add hp hr
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have e : MvPolynomial.eval x p * x i - MvPolynomial.eval y p * y i =
        (MvPolynomial.eval x p - MvPolynomial.eval y p) * x i +
          MvPolynomial.eval y p * (x i - y i) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

private lemma mvpoly_eval_lem_3 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply mvpoly_eval_lem_21
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma prime_prod_le_lem_2 (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma aux_le_lem_5327 {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem aux_lem_32500 : auxDef_4432 := by
  intro h_step_11635 h_step_8240 h_step_6393 h_step_14236 C hC n F hF e H hFH k hk a b X hX lo hi h_step_32421
  set z := auxDef_1188 n e H a (3 * b + 2) with hz
  have h_step_6479 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have h_step_21851 : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have h_step_18664 : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have h_step_53135 : Q ≤ 4 ^ (k * z) := prime_prod_le_lem_2 k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have h_step_37472 : ((auxDef_4746 C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have h_step_30511 : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ auxDef_4746 C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) h_step_30511
  have h_step_24650 : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    aux_le_lem_5327 a (by positivity) h_step_30511
  have h_step_25146 : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos h_step_24650 _
  obtain ⟨aux_sym_8606, h_step_48755⟩ : ∃ aux_sym_8606 : (Fin n → ℤ) → Prop, aux_sym_8606 = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have h_step_37738 : ∀ (x : Fin n → ℤ) (i : Fin n),
      aux_sym_8606 (x + Pi.single i (Q : ℤ)) ↔ aux_sym_8606 x := by
    intro x i
    subst h_step_48755
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (mvpoly_eval_lem_3 F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | aux_sym_8606 x} : ℝ) =
      (Q : ℝ) ^ n * mvpolyPrimeProdDef F k z := by
    subst h_step_48755
    convert h_step_11635 n F k z
  have h_step_22423 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast h_step_18664) n
  have h_step_25942 := h_step_8240 n aux_sym_8606 Q h_step_18664 h_step_37738 lo hi (X ^ (1 / ((a : ℝ) + 1))) h_step_25146
    fun i => (h_step_32421 i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_step_22423.ne'] at h_step_25942
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have h_step_4576 : ∀ X' ≥ ((auxDef_4746 C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      auxDef_13122 X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (aux_sym_4560 F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' h_step_54051
    refine (h_step_14236 C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' h_step_54051).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := h_step_4576 X h_step_37472.ge lo hi h_step_32421
  have hD := h_step_6393 n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((auxDef_4746 C n e H a (3 * b + 2) : ℕ) : ℝ) hk h_step_6479 h_step_21851 h_step_4576
  have h_step_26352 : (mvpolyEvalDef_34 F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | aux_sym_8606 x} := by
    unfold mvpolyEvalDef_34
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst h_step_48755
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have h_step_5078 : (#{x ∈ Icc lo hi | aux_sym_8606 x} : ℝ) ≤
      (mvpolyEvalDef_34 F k lo hi : ℝ) + aux_sym_4560 F z lo hi := by
    unfold mvpolyEvalDef_34 aux_sym_4560
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, h_step_50430⟩ := hx
    by_cases hpf : primeDef_10 k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra aux_sym_8036
          push Not at aux_sym_8036
          exact hpf ⟨h0, aux_sym_8036⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst h_step_48755
        exact h_step_50430 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ h_step_25146 (by positivity)]
    have h_step_3541 : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast h_step_53135
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have aux_sym_8200 : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left h_step_3541 (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have aux_sym_7719 := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have aux_sym_8433 := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 h_step_25942
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end AuxNs3019.AuxNs5030
