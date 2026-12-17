import Proofs.WittVector.WittMvpolyPoly53
import Proofs.WittVector.WittMvpolyMatrixMem4
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq4

noncomputable section
namespace aux_sym_5167.AuxNs4750
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open D

theorem aux_lem_16497 : AuxNs69 := by
  intro p hp K hK h_step_19372 r m P A aux_sym_5432 aux_sym_10280 e n c k hm hr1 hP hA h_step_4308 aux_sym_4735 hrel aux_sym_6640 hk
  have hL := aeval_mem_of_mvpoly_eval_lem_3 (p := p) (K := K) aux_lem_7032 (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := finset_sum_mem_lem_80 (p := p) m (e * 1 + n + 1)
  have h1 : (C m : AuxStruct4 K aux_decl_560) ^ p - (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : AuxStruct4 K aux_decl_560) ^ p)
    ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) (e * 1 + n + 1)
  have aux_sym_4200 : (C m : AuxStruct4 K aux_decl_560) ^ (p * (e * 1 + n + 1)) =
      (X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i *
        ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : AuxStruct4 K aux_decl_560) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : AuxStruct4 K aux_decl_560) ^ p) ^ i *
      ((X (aux_sym_1184 3 0) * X (aux_sym_1184 0 0) + X (aux_sym_1184 4 0) * X (aux_sym_1184 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have aux_sym_8526 := aux_eq_lem_1823 aux_sym_4200 hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have aux_sym_3331 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_16 r aux_sym_6640 0
  have he := (coeff_mem_of_witt_lem_16 r aux_sym_6640 1).1
  have hmem : (C m : AuxStruct4 K aux_decl_560) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {aux_sym_2528 p aux_decl_560 K (X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k r) * submoduleDef_45 p aux_decl_560 K 1 k := by
    rw [aux_sym_8526]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (aux_sym_3449 (aux_sym_3570 ha hA) ?_) (aux_sym_3449 (aux_sym_3570 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (aux_sym_3449 (aux_sym_3570 ha h_step_4308) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (aux_sym_3449 (aux_sym_3570 ha aux_sym_4735) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (aux_sym_3449 (aux_sym_3570 hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : AuxStruct4 K aux_decl_560) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end aux_sym_5167.AuxNs4750
