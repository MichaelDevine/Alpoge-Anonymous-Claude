import Proofs.WittVector.WittNumberFieldMvpoly52

namespace aux_sym_4781

open MvPolynomial

theorem exp_le_lem_63 {x : ℤ} {A : ℝ} (h : aux_sym_5167.aux_sym_17 x ≤ A) : |(x : ℝ)| ≤ Real.exp A :=
  (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)

private theorem sum_le_of_mvpoly_lem_4 {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) {d : ι →₀ ℕ} (hd : d ∈ F.support) : ∑ i, d i ≤ k := by
  rw [← Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl]
  exact (le_totalDegree hd).trans hF

theorem aux_sym_9947 {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
    (hF : F.totalDegree ≤ k) : F.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  calc F.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        refine Finset.card_le_card_of_injOn (⇑) (fun d hd => ?_) DFunLike.coe_injective.injOn
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
        exact fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
          (Finset.mem_univ i)).trans (sum_le_of_mvpoly_lem_4 hF hd)
    _ = (k + 1) ^ Fintype.card ι := by simp

private theorem exp_prod_le_of_sum_lem {ι : Type} [Fintype ι] {z : ι → ℤ} {d : ι →₀ ℕ} {k : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ Real.exp B) (hd : ∑ i, d i ≤ k) :
    |∏ i, (z i : ℝ) ^ d i| ≤ Real.exp (k * B) := by
  calc |∏ i, (z i : ℝ) ^ d i| ≤ ∏ i, Real.exp B ^ d i := by
        rw [Finset.abs_prod]
        gcongr with i
        rw [abs_pow]
        gcongr
        exact hz i
    _ = Real.exp ((∑ i, d i : ℕ) * B) := by rw [Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul]
    _ ≤ Real.exp (k * B) := by gcongr

theorem eval_le_of_mvpoly_lem_2 {ι : Type} [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) {k : ℕ} {A B : ℝ}
    (hF : F.totalDegree ≤ k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ a, aux_sym_5167.aux_sym_17 (F.coeff a) ≤ A)
    (hz : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ B) : aux_sym_5167.aux_sym_17 (eval z F) ≤ A + k * B + k * Fintype.card ι := by
  set N := Fintype.card ι
  have hE : |(eval z F : ℝ)| ≤ F.support.card * Real.exp (A + k * B) := by
    rw [eval_eq', ← nsmul_eq_mul, ← Finset.sum_const]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
    rw [abs_mul, Real.exp_add]
    exact mul_le_mul (exp_le_lem_63 (hc d))
      (exp_prod_le_of_sum_lem hB (fun l => exp_le_lem_63 (hz l)) (sum_le_of_mvpoly_lem_4 hF hd))
      (abs_nonneg _) (Real.exp_pos _).le
  have hcard : (F.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ N := by
    exact_mod_cast aux_sym_9947 hF
  have aux_sym_4200 : 1 ≤ Real.exp (A + k * B) := Real.one_le_exp (by positivity)
  have hM : max 1 |(eval z F : ℝ)| ≤ ((k : ℝ) + 1) ^ N * Real.exp (A + k * B) := by
    refine max_le ?_ (hE.trans (by gcongr))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) aux_sym_4200
  have aux_sym_5417 : Real.log ((k : ℝ) + 1) ≤ k := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity)]
  calc aux_sym_5167.aux_sym_17 (eval z F) ≤ Real.log (((k : ℝ) + 1) ^ N * Real.exp (A + k * B)) :=
        Real.log_le_log (by positivity) hM
    _ = N * Real.log ((k : ℝ) + 1) + (A + k * B) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    _ ≤ A + k * B + k * N := by linarith [mul_le_mul_of_nonneg_left aux_sym_5417 N.cast_nonneg]

end aux_sym_4781
