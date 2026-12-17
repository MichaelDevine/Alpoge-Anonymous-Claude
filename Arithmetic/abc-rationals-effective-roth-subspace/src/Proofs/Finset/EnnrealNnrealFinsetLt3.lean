import Proofs.General.ExpLogEnnreal

open scoped ENNReal

namespace aux_sym_5167.AuxNs2379

theorem aux_lt_lem_462 {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : aux_sym_177 p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem sum_eq_of_ennreal_nnreal_lem_16 {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

theorem sum_prod_eq_of_ennreal_lem_3 (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_eq_of_ennreal_nnreal_lem_16]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]

theorem sum_prod_eq_of_ennreal_lem_4 {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [sum_prod_eq_of_ennreal_lem_3 n fun j k => (y ^ c j) ^ k]
  simp_rw [ENNReal.tsum_geometric]

end aux_sym_5167.AuxNs2379
