import Proofs.CombinatoricsGraph.DSizeCombinatoricsGraphEq

namespace Arithmetic2.IntegralPoints.AllDegrees
open D NumberField Polynomial

def coreArithmeticDef_1018 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem log_le_of_exp_lem_50 {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ coreArithmeticDef_1018 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with h_step_hyp_55996
  set e : ℕ := N * (N + 1) with h_step_hyp_48986
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by rw [h_step_hyp_55996]; positivity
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
  have diff_on_diff_exists_lem_8 : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8 N) (Nat.cast_nonneg N)
  have h_mem_hyp_1032 : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := diff_on_diff_exists_lem_8 N
    have h4 := diff_on_diff_exists_lem_8 (N + 1)
    have h5 := diff_on_diff_exists_lem_8 (a * N)
    rw [h_step_hyp_55996]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_eq_hyp_1048 : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_1032 he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_eq_hyp_3036 : (e : ℝ) = N * (N + 1) := by rw [h_step_hyp_48986]; push_cast; ring
  have h_step_hyp_41694 : (coreArithmeticDef_1018 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_eq_hyp_3036]
    unfold coreArithmeticDef_1018
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_step_hyp_44916 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have core_arithmetic_eq_lem_23628 : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_step_hyp_41694]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_step_hyp_44916) hL]

theorem combinatorics_graph_eq_lem_1054 : IsMvpolyPolyFinrankLePred8 coreArithmeticDef_1018 := by
  intro a N d F _ _ _ G H L hL hG hHN h_tot_deg_hyp_2 h_eq_hyp_9156 hHL m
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
  refine log_le_of_exp_lem_50 a N d hL ?_
  calc house (((mvpolyPolyMvpolyDef_360 G H).coeff m : 𝓞 F) : F) ≤ IsMvpolyPolySuppLePred4 (mvpolyPolyMvpolyDef_360 G H) := coeff_le_of_mvpoly_poly_lem_24 _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := diff_det_eq_of_matrix_lem_6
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

end Arithmetic2.IntegralPoints.AllDegrees
