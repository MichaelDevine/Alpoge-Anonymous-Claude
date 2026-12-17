import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511

open scoped NNReal
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n}

theorem aux_sym_190.AuxNs2514.aux_le_lem_10540 (hN : K.AuxNs2514) (I : K.C) : 0 ≤ K.aux_sym_90 I ∧ K.aux_sym_90 I ≤ K.x := by
  unfold aux_sym_190.aux_sym_90
  split_ifs
  exacts [⟨le_rfl, hN.aux_sym_9445.2.2.2.2.2⟩, ⟨hN.aux_sym_9445.2.2.2.2.2, le_rfl⟩]

theorem aux_sym_190.AuxNs2514.aux_le_lem_5242 (hN : K.AuxNs2514) (t : ℝ) (I : K.C) : K.aux_sym_7415 t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I := by
  unfold aux_sym_190.aux_sym_7415
  split_ifs
  · exact le_rfl
  · linarith [(hN.aux_le_lem_10540 I).2, hN.flat.2, hN.aux_lt_lem_956, div_pos hN.aux_lt_lem_956 (hN.aux_lt_lem_883 12)]

theorem aux_sym_190.AuxNs2514.eq_zero_of_exp_lem_2 (hN : K.AuxNs2514) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.aux_sym_7415 t I))) : z = 0 := by
  have aux_sym_5952 : 100 ≤ K.J := by
    have h := hN.aux_le_lem_17 hN.aux_lt_lem_956.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.aux_sym_9445.1, hN.aux_sym_9445.2.1, hN.aux_sym_9445.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.aux_sym_7415 t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, aux_sym_190.aux_sym_7415, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem log_lt_of_nnreal_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.AuxNs2514)
    (hR : AuxNs2081 K dep τ) {R : AuxNs62 K dep τ} {q : Nat.Primes} {m : ℕ} (hg : aux_sym_8606 R q m) {l : ι}
    (h : top K τ l ≠ aux_sym_74 K τ l) : (m * aux_sym_74 K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.aux_sym_9445.1])) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
