import Proofs.NumberField.NumberFieldMvpolyPolyLe17

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Polynomial aux_sym_5167.D

variable {F : Type} [Field F] [NumberField F]

theorem exp_coeff_le_of_mvpoly_lem_2 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : AuxNs6769 a N G) (hHN : H.natDegree ≤ N) (h_step_22732 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_step_52494 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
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
  calc house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F) ≤ coeffSumDef_2 (mvpolyNormDef_2 G H) := coeff_le_lem_19 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := aux_sym_6395
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem log_coeff_le_of_mvpoly_lem_10 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : AuxNs6769 a N G) (hHN : H.natDegree ≤ N) (h_step_22732 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_step_52494 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := exp_coeff_le_of_mvpoly_lem_2 hL hG hHN h_step_22732 h_step_52494 hHL m
  rw [hQe] at h
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_17581 : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have h_step_8187 : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_4735 : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have h_step_40752 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le h_step_8187 aux_sym_4735
  have h_step_21492 : (N : ℝ) ≤ Y := h_step_17581.trans (le_mul_of_one_le_right (by linarith) aux_sym_4735)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ aux_sym_6804 h_step_21492 N)
  have hbound : house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ h_step_40752) hbound
  have h_step_6634 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((mvpolyNormDef_2 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end aux_sym_5167.aux_sym_10058
