module

public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Finset

private lemma mvpoly_poly_dvd_lem_34 {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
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

private lemma mvpoly_poly_dvd_lem {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    q ∣ MvPolynomial.eval (x + Pi.single i q) F - MvPolynomial.eval x F := by
  apply mvpoly_poly_dvd_lem_34
  intro j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma prime_prod_le_lem (k z : ℕ) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k ≤ 4 ^ (k * z) := by
  rw [Finset.prod_pow, mul_comm k z, pow_mul]
  have h := primorial_le_four_pow z
  unfold primorial at h
  exact Nat.pow_le_pow_left h k

private lemma polynomial_rings_le_lem_976 {M X : ℝ} (a : ℕ) (hM : 0 ≤ M) (hX : M ^ (a + 1) ≤ X) :
    M ≤ X ^ (1 / ((a : ℝ) + 1)) := by
  have h1 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    Real.rpow_le_rpow (pow_nonneg hM _) hX (by positivity)
  have h2 : (M ^ (a + 1)) ^ (1 / ((a : ℝ) + 1)) = M := by
    rw [one_div, show ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero a)
  rwa [h2] at h1

theorem polynomial_rings_eq_lem_7250 : IsArtinGaloisEqPred720 := by
  intro h_step_hyp_13192 h_step_hyp_9386 h_eq_hyp_1110 h_step_hyp_16146 C hC n F hF e H hFH k hk a b X hX lo hi h_integral_hyp_32
  set z := polynomialRingsDef_120 n e H a (3 * b + 2) with hz
  have h_lt_hyp_260 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
  have h_le_hyp_6070 : 1 / ((a : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  set Q : ℕ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k with hQ
  have h_lt_hyp_742 : 0 < Q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.Prime.pos (mem_filter.1 hp).2) _
  have h_le_hyp_14684 : Q ≤ 4 ^ (k * z) := prime_prod_le_lem k z
  set M : ℕ := 6 * n * (b + 1) * 4 ^ (k * z) + 1 with hM
  have h_le_hyp_10522 : ((absDef_212 C n e H a (3 * b + 2) : ℕ) : ℝ) ≤ X := by
    refine le_trans ?_ hX
    exact_mod_cast Nat.le_add_right _ _
  have h_step_hyp_34626 : (M : ℝ) ^ (a + 1) ≤ X := by
    refine le_trans ?_ hX
    have h : M ^ (a + 1) ≤ absDef_212 C n e H a (3 * b + 2) + M ^ (a + 1) :=
      Nat.le_add_left _ _
    exact_mod_cast h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.le_add_left 1 _
  have hX1 : 1 ≤ X := le_trans (one_le_pow₀ hM1) h_step_hyp_34626
  have h_norm_lt_hyp_42 : 0 < X := by linarith
  have hL : (M : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) :=
    polynomial_rings_le_lem_976 a (by positivity) h_step_hyp_34626
  have h_lt_hyp_998 : 0 < X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_pos_of_pos h_norm_lt_hyp_42 _
  obtain ⟨CoreArithmeticNs3170, h_step_hyp_55074⟩ : ∃ CoreArithmeticNs3170 : (Fin n → ℤ) → Prop, CoreArithmeticNs3170 = fun x =>
      ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F :=
    ⟨_, rfl⟩
  classical
  have h_step_hyp_42736 : ∀ (x : Fin n → ℤ) (i : Fin n),
      CoreArithmeticNs3170 (x + Pi.single i (Q : ℤ)) ↔ CoreArithmeticNs3170 x := by
    intro x i
    subst h_step_hyp_55074
    refine forall₂_congr fun p hp => not_congr ?_
    apply dvd_iff_dvd_of_dvd_sub
    refine dvd_trans ?_ (mvpoly_poly_dvd_lem F (Q : ℤ) x i)
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => p ^ k) hp
  have hG₀ : (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | CoreArithmeticNs3170 x} : ℝ) =
      (Q : ℝ) ^ n * mvpolyPolyPrimeDef_22 F k z := by
    subst h_step_hyp_55074
    convert h_step_hyp_13192 n F k z
  have h_nat_deg_hyp_20 : (0 : ℝ) < (Q : ℝ) ^ n := pow_pos (by exact_mod_cast h_lt_hyp_742) n
  have h_step_hyp_29370 := h_step_hyp_9386 n CoreArithmeticNs3170 Q h_lt_hyp_742 h_step_hyp_42736 lo hi (X ^ (1 / ((a : ℝ) + 1))) h_lt_hyp_998
    fun i => (h_integral_hyp_32 i).2.2
  rw [hG₀, mul_div_assoc, mul_div_cancel_left₀ _ h_nat_deg_hyp_20.ne'] at h_step_hyp_29370
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h3 : ((3 * b + 2 : ℕ) : ℝ) + 1 = 3 * ((b : ℝ) + 1) := by push_cast; ring
  have h_step_hyp_5206 : ∀ X' ≥ ((absDef_212 C n e H a (3 * b + 2) : ℕ) : ℝ), ∀ lo' hi' : Fin n → ℤ,
      IsPolynomialRingsLePred194 X' (1 / ((a : ℝ) + 1)) lo' hi' →
        (cardDef_46 F z lo' hi' : ℝ) ≤ 1 / (3 * ((b : ℝ) + 1)) * #(Icc lo' hi') := by
    intro X' hX' lo' hi' h_step_hyp_61090
    refine (h_step_hyp_16146 C hC n F hF e H hFH a (3 * b + 2) X' hX' lo' hi' h_step_hyp_61090).trans (le_of_eq ?_)
    rw [h3]
    ring
  have hT := h_step_hyp_5206 X h_le_hyp_10522.ge lo hi h_integral_hyp_32
  have hD := h_eq_hyp_1110 n F k z (1 / (3 * ((b : ℝ) + 1))) (1 / ((a : ℝ) + 1))
    ((absDef_212 C n e H a (3 * b + 2) : ℕ) : ℝ) hk h_lt_hyp_260 h_le_hyp_6070 h_step_hyp_5206
  have h_subset_hyp_140 : (mvpolyPolyAbsDef_34 F k lo hi : ℝ) ≤ #{x ∈ Icc lo hi | CoreArithmeticNs3170 x} := by
    unfold mvpolyPolyAbsDef_34
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    subst h_step_hyp_55074
    exact fun p hp => hx.2.2 p (mem_filter.1 hp).2
  have h_mem_hyp_440 : (#{x ∈ Icc lo hi | CoreArithmeticNs3170 x} : ℝ) ≤
      (mvpolyPolyAbsDef_34 F k lo hi : ℝ) + cardDef_46 F z lo hi := by
    unfold mvpolyPolyAbsDef_34 cardDef_46
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (card_le_card fun x hx => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, h_step_hyp_56972⟩ := hx
    by_cases hpf : IsMvpolyPolyPrimeNeZeroPred k (MvPolynomial.eval x F)
    · exact Or.inl ⟨hxB, hpf⟩
    · refine Or.inr ⟨hxB, ?_⟩
      by_cases h0 : MvPolynomial.eval x F = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ MvPolynomial.eval x F := by
          by_contra coeff_ne_zero_of_val_lem
          push Not at coeff_ne_zero_of_val_lem
          exact hpf ⟨h0, coeff_ne_zero_of_val_lem⟩
        obtain ⟨p, hp, hd⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hd⟩
        by_contra hpz
        push Not at hpz
        subst h_step_hyp_55074
        exact h_step_hyp_56972 p (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩) hd
  have he : 2 * n * Q / X ^ (1 / ((a : ℝ) + 1)) ≤ 1 / (3 * ((b : ℝ) + 1)) := by
    rw [div_le_div_iff₀ h_lt_hyp_998 (by positivity)]
    have h_exp_hyp_10 : (Q : ℝ) ≤ 4 ^ (k * z) := by exact_mod_cast h_le_hyp_14684
    have hMr : (M : ℝ) = 6 * n * ((b : ℝ) + 1) * 4 ^ (k * z) + 1 := by
      rw [hM]
      push_cast
      ring
    have mvpoly_poly_tot_deg_le_lem_206 : (n : ℝ) * ((b : ℝ) + 1) * Q ≤ n * ((b : ℝ) + 1) * 4 ^ (k * z) :=
      mul_le_mul_of_nonneg_left h_exp_hyp_10 (by positivity)
    nlinarith
  have hN : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have matrix_linear_eq_zero_lem_1192 := mul_le_mul_of_nonneg_right he hN
  have hD1 := mul_le_mul_of_nonneg_right hD.1 hN
  have val_fld_5152 := mul_le_mul_of_nonneg_right hD.2 hN
  have hB := abs_le.1 h_step_hyp_29370
  have hw : (#(Icc lo hi) : ℝ) / ((b : ℝ) + 1) =
      3 * (1 / (3 * ((b : ℝ) + 1)) * #(Icc lo hi)) := by
    field_simp
  rw [abs_le, hw]
  constructor <;> nlinarith

end Corollaries.ArtinGaloisNs2296
