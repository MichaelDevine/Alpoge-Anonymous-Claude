import Proofs.CombinatoricsGraph.DSizeCombinatoricsGraphEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Polynomial Arithmetic2.D

variable {F : Type} [Field F] [NumberField F]

theorem exp_coeff_le_of_mvpoly_poly_lem_2 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : PolynomialRingsBoxNs2 a N G) (hHN : H.natDegree ≤ N) (h_tot_deg_hyp_2 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_eq_hyp_9156 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
  have h_measurable_hyp_90 : G.Monic := hG.monic
  have h_log_le_hyp_542 : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have val_fld_2826 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have h_cont_hyp_150 : ∀ k, IsMvpolyPolySuppLePred4 (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    exp_le_of_mvpoly_poly_lem_8 _ (hG.coeff_nat_deg_le_of_mvpoly_poly_lem_2 k) (h_eq_hyp_9156 k)
  have h_ne_zero_hyp_124 : ∀ k, IsMvpolyPolySuppLePred4 (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    exp_le_of_mvpoly_poly_lem_8 _ (h_tot_deg_hyp_2 k) (hHL k)
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), IsMvpolyPolySuppLePred4 (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [h_step_hyp_21066]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mvpoly_poly_supp_le_lem_44 _)
  have h_eq_hyp_8844 : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => h_cont_hyp_150 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [h_step_hyp_21066]
    linarith
  have hM : ∀ i j, IsMvpolyPolySuppLePred4
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_hyp_90).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [h_step_hyp_21066, ← h_log_le_hyp_542]
    exact matrix_coeff_le_of_mvpoly_poly_lem_2 G h_measurable_hyp_90 i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' h_measurable_hyp_90).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, h_log_le_hyp_542]
  have hP : ∀ i j, IsMvpolyPolySuppLePred4
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h_measurable_hyp_90).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans (mul_le_mul (h_ne_zero_hyp_124 k) ?_ (mvpoly_poly_supp_le_lem_44 _) (by positivity))
    have h := card_le_of_mvpoly_poly_lem_22 _ hB0 hM k i j
    rwa [hcard] at h
  have diff_det_eq_of_matrix_lem_6 : IsMvpolyPolySuppLePred4 (mvpolyPolyMvpolyDef_360 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := det_card_le_of_mvpoly_poly_lem _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := sum_le_lem_1562 N hs1 val_fld_2826 hB0 h_eq_hyp_8844
  calc house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F) ≤ IsMvpolyPolySuppLePred4 (mvpolyPolyMvpolyDef_360 G H) := coeff_le_of_mvpoly_poly_lem_24 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := diff_det_eq_of_matrix_lem_6
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem log_coeff_le_of_mvpoly_poly_lem_10 {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : PolynomialRingsBoxNs2 a N G) (hHN : H.natDegree ≤ N) (h_tot_deg_hyp_2 : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (h_eq_hyp_9156 : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := exp_coeff_le_of_mvpoly_poly_lem_2 hL hG hHN h_tot_deg_hyp_2 h_eq_hyp_9156 hHL m
  rw [hQe] at h
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_le_hyp_4876 : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have val_fld_2826 : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have h_le_hyp_11368 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le h_step_hyp_9322 val_fld_2826
  have h_ideal_eq_hyp_24 : (N : ℝ) ≤ Y := h_le_hyp_4876.trans (le_mul_of_one_le_right (by linarith) val_fld_2826)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ val_fld_4070 h_ideal_eq_hyp_24 N)
  have hbound : house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ h_le_hyp_11368) hbound
  have h_log_hyp_64 : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end Arithmetic2.AllDegreesForm
