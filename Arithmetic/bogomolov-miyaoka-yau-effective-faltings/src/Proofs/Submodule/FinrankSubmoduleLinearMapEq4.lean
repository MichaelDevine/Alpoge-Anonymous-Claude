import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace aux_sym_10485

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : AuxNs4519 K W N)

lemma aux_lem_238 (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma aux_eq_lem_121 (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma of_finrank_submodule_lem (aux_sym_5944 : Z.AuxNs263) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (aux_sym_2961 : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := aux_sym_5944.step ⊥ l bot_le (by simp [aux_sym_332, aux_sym_2961])
  have h2 := aux_sym_5944.step l Q hl (by simp [aux_sym_332, aux_sym_2961, hQ]; norm_num)
  rw [aux_sym_5944.bot.1, aux_sym_5944.bot.2, sub_zero, sub_zero] at h1
  have hs := aux_sym_5944.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, aux_lem_238, aux_eq_lem_121] at h2 ⊢
  push_cast
  linarith

lemma sum_lem_2 (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end aux_sym_10485

theorem aux_sym_10485 : auxDef_13391 := by
  intro hI K W N _ _ _ _ _ Z aux_sym_5944 Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z aux_sym_5944
  have hh : 0 < Z.B Z.H Z.H := aux_sym_5944.aux_sym_5331.1
  set h := Z.B Z.H Z.H with h_step_41166
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX h_step_37984 m hm l hl E hE h_step_26297
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with h_step_47949
  clear_value Y
  have h_step_16517 : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := aux_sym_10485.of_finrank_submodule_lem Z aux_sym_5944 Q (l i) hQ (hl i).1 (hl i).2
    simp only [h_step_47949, hy]; linarith
  have h_step_6141 : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := aux_sym_5944.pos (l i)
    simp only [h_step_47949, hT, map_sub, aux_sym_10485.aux_eq_lem_121]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have h_step_10826 : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, aux_sym_10485.sum_lem_2 Z Q m hm l]
    simp [hD, h_step_47949]
  obtain ⟨t, h_step_40009⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have aux_sym_9449 : 0 ≤ t := by rw [h_step_40009]; positivity
  have htm : t * m = 1 := by
    rw [h_step_40009]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with h_step_38171
  clear_value S
  have h_step_45991 : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [h_step_10826, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, aux_sym_10485.aux_eq_lem_121, h_step_38171, Finset.mul_sum, h_step_40009]
  have h_step_6679 : 0 ≤ Z.B Z.H E := (aux_sym_5944.aux_sym_3640 E h_step_26297).2
  have h_step_5195 : |Z.B Z.H X| ≤ |a| := h_step_37984.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := h_step_38171 ▸ Finset.sum_le_sum fun i _ => h_step_6141 i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have aux_sym_4074 : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have h_step_34884 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) h_step_5195 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, aux_sym_10485.aux_lem_238, aux_sym_10485.aux_eq_lem_121, h_step_16517]
      rw [← h_step_40009]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b h_step_34884
  rw [← h_step_10826] at hq
  have h_step_7784 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := h_step_6141 i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, aux_sym_10106⟩ | ⟨h5, aux_sym_10106⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, h_step_38171]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have aux_sym_989 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (h_step_34884 j).1
  have h_step_25814 : ∑ j, b j ≤ R := by
    rw [h_step_7784, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs aux_sym_9449
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have h_step_49614 : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ aux_sym_989 h_step_25814 2)
  have h_step_266 : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at h_step_49614
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have h_step_2433 : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have h_step_31216 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [h_step_266, h_step_31216], ?_⟩
  have h_step_37424 : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST aux_sym_9449
    have h_step_21241 : t * (m * T) = (t * m) * T := by ring
    rw [h_step_21241, htm, one_mul] at this; exact this
  rw [h_step_45991]
  linarith only [le_abs_self T, h_step_5195, le_abs_self (Z.B Z.H X), h_step_37424, h_step_2433]

end aux_sym_5167.AuxNs6225.aux_sym_25
