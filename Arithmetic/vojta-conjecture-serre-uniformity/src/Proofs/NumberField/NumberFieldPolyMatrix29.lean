import Proofs.NumberField.NumberFieldMvpolyPolyLe17

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open D NumberField Polynomial

def auxDef_4771 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem log_le_of_exp_lem_29 {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ auxDef_4771 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h_step_49587
  set e : ℕ := N * (N + 1) with h_step_43349
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_step_17208 : (0 : ℝ) < Q := by rw [h_step_49587]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have aux_sym_5417 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (aux_sym_5417 N) (Nat.cast_nonneg N)
  have h_step_12739 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := aux_sym_5417 N
    have h4 := aux_sym_5417 (N + 1)
    have h5 := aux_sym_5417 (a * N)
    rw [h_step_49587]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_step_6129 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h_step_12739 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_17342 : (e : ℝ) = N * (N + 1) := by rw [h_step_43349]; push_cast; ring
  have h_step_36781 : (auxDef_4771 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_step_17342]
    unfold auxDef_4771
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_step_39651 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have aux_sym_10106 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_step_36781]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_step_39651) hL]

theorem aux_lem_6182 : numberFieldMvpolyPolyDef_12 auxDef_4771 := by
  intro a N d F _ _ _ G H L hL hG hHN h_step_22732 h_step_52494 hHL m
  have h_step_40784 : G.Monic := hG.monic
  have h_step_27925 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have aux_sym_4735 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have h_step_32086 : ∀ k, coeffSumDef_2 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    exp_le_of_mvpoly_log_lem_2 _ (hG.mvpoly_coeff_le_lem_12 k) (h_step_52494 k)
  have h_step_3871 : ∀ k, coeffSumDef_2 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    exp_le_of_mvpoly_log_lem_2 _ (h_step_22732 k) (hHL k)
  obtain ⟨B, h_step_18648⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), coeffSumDef_2 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [h_step_18648]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => aux_le_lem_2046 _)
  have h_step_50523 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => h_step_32086 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [h_step_18648]
    linarith
  have hM : ∀ i j, coeffSumDef_2
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_step_40784).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [h_step_18648, ← h_step_27925]
    exact poly_finset_le_of_mvpoly_lem_4 G h_step_40784 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' h_step_40784).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_step_27925]
  have hP : ∀ i j, coeffSumDef_2
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_step_40784).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (aux_sym_7141 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (aux_le_lem_5221 _ _).trans (mul_le_mul (h_step_3871 k) ?_ (aux_le_lem_2046 _) (by positivity))
    have h := card_le_of_mvpoly_matrix_lem_2 _ hB0 hM k i j
    rwa [hcard] at h
  have aux_sym_6395 : coeffSumDef_2 (mvpolyNormDef_2 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := det_card_le_of_mvpoly_lem _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := finset_sum_le_lem_143 N hs1 aux_sym_4735 hB0 h_step_50523
  refine log_le_of_exp_lem_29 a N d hL ?_
  calc house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F) ≤ coeffSumDef_2 (mvpolyNormDef_2 G H) := coeff_le_lem_19 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := aux_sym_6395
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end aux_sym_5167.AuxNs4750.AuxNs3829
