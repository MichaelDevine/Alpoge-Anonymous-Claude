module

public import Proofs.NumberField.NumberFieldMod

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open Finset

private lemma aux_lt_lem_863 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma aux_le_lem_9709 (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have h_step_21241 : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, h_step_21241]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma aux_le_lem_6130 {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma aux_le_lem_4425 {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((aux_le_lem_9709 _).trans (aux_le_lem_6130 le_rfl))

private lemma aux_le_lem_3301 {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (aux_lt_lem_863 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma aux_le_lem_2291 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  aux_le_lem_4425 ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (aux_lt_lem_863 _).le

private lemma aux_le_lem_6017 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  aux_le_lem_4425 ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (aux_lt_lem_863 _).le

private lemma aux_le_lem_8612 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  aux_le_lem_4425 ha hb h₁ h₂ fun _ ha hb => aux_le_lem_3301 ha hb

private lemma aux_le_lem_5897 {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  aux_le_lem_4425 ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (aux_le_lem_3301 ha ha)

private lemma aux_le_lem_4715 {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (aux_le_lem_6130 (hu.trans (ack_mono_right 27 (by omega)))))

private lemma aux_le_lem_2982 {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma aux_le_lem_7008 {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma aux_le_lem_563 (D d : ℕ) :
    |logDef_144 D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold logDef_144
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma aux_le_lem_4083 {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈logSqrtDef_9 N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have h_step_50050 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_step_37854 : (0 : ℝ) < A := by linarith
  have aux_sym_989 : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ h_step_37854]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one h_step_37854]; exact h_step_50050
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt aux_sym_989.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have h_step_45122 : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have h_step_46586 : Real.log A ≤ K :=
    (Real.log_le_self h_step_37854.le).trans (by exact_mod_cast hA)
  have h_step_33088 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold logSqrtDef_9
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem aux_lem_21027 : auxDef_13177 := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr h_step_54465 h_step_4662 h_step_31857 h_step_43098 h_step_33566 bN aux_sym_4334 aux_sym_1749 g n d
  unfold auxDef_13551 at h_step_54465 h_step_4662 h_step_31857 h_step_43098 h_step_33566 bN aux_sym_4334 aux_sym_1749
  dsimp only [finsetSumDef_45]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := auxDef_11521 M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈logSqrtDef_9 N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have h_step_10337 : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((h_step_4662 g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (aux_le_lem_4083 ((bN g M).trans (ack_le_ack hr le_rfl))
            ((aux_sym_4334 g M).trans (ack_le_ack hr le_rfl)) (aux_sym_1749 g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ h_step_10337)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_step_38824 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logDef_144 D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈logSqrtDef_9 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logDef_144 D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (aux_le_lem_563 D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈logSqrtDef_9 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (h_step_38824.trans (Nat.cast_le.mpr (aux_le_lem_7008 (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have hn : n ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have hd : d ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have h_step_21241 : 8 ≤ ack 27 (x + 0) := aux_le_lem_2982 (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    aux_le_lem_4715 hr (h_step_54465 g n) (aux_le_lem_2982 (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    aux_le_lem_4715 hr (h_step_31857 g) (aux_le_lem_2982 (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    aux_le_lem_4715 hr (h_step_43098 g) (aux_le_lem_2982 (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    aux_le_lem_4715 hr (h_step_33566 g) (aux_le_lem_2982 (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    aux_le_lem_6017 (aux_le_lem_6017 hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have h_step_40482 : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    aux_le_lem_6017 hP hP (by norm_num) (by norm_num)
  have h_step_7816 : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    aux_le_lem_6017 hM₁ h_step_40482 (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := aux_le_lem_6017 h_step_21241 h_step_7816 (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := aux_le_lem_8612 hMb h2 (by norm_num) (by norm_num)
  have h_step_24703 : 4 * M ^ 2 ≤ ack 27 (x + 8) := aux_le_lem_6017 h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := aux_le_lem_6017 h2 hg (by norm_num) (by norm_num)
  have h_step_38512 : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    aux_le_lem_8612 h_step_24703 h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    aux_le_lem_5897 h_step_38512 (by norm_num)
  have h_step_53173 : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := aux_le_lem_6017 hd h_step_24703 (by norm_num) (by norm_num)
  have aux_sym_8200 : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    aux_le_lem_6017 hfac h_step_53173 (by norm_num) (by norm_num)
  have h_step_46571 : D ≤ ack 27 (x + 12) := by
    rw [hD, auxDef_11521]
    exact aux_le_lem_2291 aux_sym_8200 h_step_24703 (by norm_num) (by norm_num)
  have h_step_16601 : D * d ≤ ack 27 (x + 13) := aux_le_lem_6017 h_step_46571 hd (by norm_num) (by norm_num)
  have h_step_56129 : g + M ≤ ack 27 (x + 7) := aux_le_lem_2291 hg hMb (by norm_num) (by norm_num)
  have h_step_6436 : g + M + 5 ≤ ack 27 (x + 8) := aux_le_lem_2291 h_step_56129 h5 (by norm_num) (by norm_num)
  have h_step_33515 : K ≤ ack 27 (x + 9) := aux_le_lem_4715 le_rfl le_rfl h_step_6436 (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := aux_le_lem_5897 h_step_33515 (by norm_num)
  have h_step_11332 : 4 * g ≤ ack 27 (x + 1) := aux_le_lem_6017 h4 hg (by norm_num) (by norm_num)
  have h_step_19372 : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    aux_le_lem_8612 hKf h_step_11332 (by norm_num) (by norm_num)
  have h_step_48209 : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    aux_le_lem_6017 h_step_33515 h_step_19372 (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    aux_le_lem_2291 h_step_48209 h_step_33515 (by norm_num) (by norm_num)
  have h_step_27242 : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    aux_le_lem_6017 h_step_16601 hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := aux_le_lem_2291 hg hn (by norm_num) (by norm_num)
  have h_step_48545 : g + n + M ≤ ack 27 (x + 7) := aux_le_lem_2291 hgn hMb (by norm_num) (by norm_num)
  have h_step_45408 : g + n + M + D * d ≤ ack 27 (x + 14) :=
    aux_le_lem_2291 h_step_48545 h_step_16601 (by norm_num) (by norm_num)
  have h_step_18695 : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    aux_le_lem_2291 h_step_45408 h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := aux_le_lem_4715 le_rfl le_rfl h_step_18695 (by norm_num)
  have h_step_12338 : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    aux_le_lem_2291 hQb h_step_27242 (by norm_num) (by norm_num)
  have h_step_4782 : D * d + 1 ≤ ack 27 (x + 14) := aux_le_lem_2291 h_step_16601 h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    aux_le_lem_6017 h_step_4782 h_step_12338 (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := aux_le_lem_5897 h_step_46571 (by norm_num)
  have h_step_44894 : D + D.factorial ≤ ack 27 (x + 14) := aux_le_lem_2291 h_step_46571 hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    aux_le_lem_6017 h_step_16601 h_step_44894 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := aux_le_lem_2291 hg h1 (by norm_num) (by norm_num)
  have h_step_19107 : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    aux_le_lem_6017 hg1 hdisc (by norm_num) (by norm_num)
  exact aux_le_lem_2291 h_step_19107 hS (by norm_num) (by norm_num)

end aux_sym_5167.aux_sym_6953.AuxNs6654
