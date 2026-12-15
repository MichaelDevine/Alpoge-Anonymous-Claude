import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs3952
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma core_arithmetic_eq_of_abs_lem_10 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (sum_eq_lem_1714 ε v l).2.Sublist l
  | _, [] => by simp [sum_eq_lem_1714]
  | v, i :: l => by
    unfold sum_eq_lem_1714
    split_ifs
    · exact (core_arithmetic_eq_of_abs_lem_10 ε _ l).cons_cons i
    · exact (core_arithmetic_eq_of_abs_lem_10 ε v l).cons i

private lemma core_arithmetic_eq_lem_19626 (hN : DyadicSignedPlaquetteExpansion) (g : Order.CoreArithmeticNs212 d) : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem g) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem g) = g :=
  Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = g) (hN d g).exists

private lemma core_arithmetic_eq_lem_5228 (hN : DyadicSignedPlaquetteExpansion) {g : Order.CoreArithmeticNs212 d} {l : List (Fin d)} (hl : PolynomialRingsNs6 l) (hw : abs_sum_exists_of_deg_lem l = g) :
    sum_exists_of_lin_indep_lem g = l :=
  (hN d g).unique (core_arithmetic_eq_lem_19626 hN g) ⟨hl, hw⟩

private lemma core_arithmetic_eq_lem_2616 {a b : Fin d} (h : a < b) : matrix_linear_eq_lem_192 (some a) (some b) = 1 := by
  simp only [matrix_linear_eq_lem_192]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma core_arithmetic_lt_of_abs_lem_14 : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → coreArithmeticDef_2112 l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [coreArithmeticDef_2112]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := core_arithmetic_lt_of_abs_lem_14 (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [coreArithmeticDef_2112, List.length_cons] at ih ⊢
    rw [core_arithmetic_eq_lem_2616 hab]
    push_cast at ih ⊢
    omega

private lemma core_arithmetic_lt_lem_674 (hN : DyadicSignedPlaquetteExpansion) (hW : IsCombinatoricsGraphMemPred) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (core_arithmetic_eq_of_abs_lem_10 ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have h_step_hyp_28732 : derivDef_8 ε w (coreArithmeticDef_36 S) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [h_step_hyp_28732, core_arithmetic_eq_lem_5228 hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem sum_mem_lem_1826 (hN : DyadicSignedPlaquetteExpansion) (hB : MatrixLinearNs118) (hW : IsCombinatoricsGraphMemPred) (hBC : IsCardAbsSumExistsPred)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (val_fld_4070 : 0 < N) (h1 : derivDef_8 ε v (coreArithmeticDef_36 S ^ N) = 1)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ j, 0 < j → j < N → derivDef_8 ε v (coreArithmeticDef_36 S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ j)) (coreArithmeticDef_36 S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, derivDef_8 ε w (g * h) = derivDef_8 ε w g * derivDef_8 ε (combinatoricsGraphDef_16 ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have h_step_hyp_47714 : sum_exists_of_lin_indep_lem (1 : Order.CoreArithmeticNs212 (d + 2)) = [] := core_arithmetic_eq_lem_5228 hN (by simp [PolynomialRingsNs6]) (by simp [abs_sum_exists_of_deg_lem])
  have hlen : ∀ w, derivDef_8 ε w (coreArithmeticDef_36 S) ≠ 1 →
      coreArithmeticDef_330 (derivDef_8 ε w (coreArithmeticDef_36 S)) = ((sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 S))).length : ℤ) - 1 := by
    intro w hw
    have coeff_ne_zero_of_val_lem : sum_exists_of_lin_indep_lem (derivDef_8 ε w (coreArithmeticDef_36 S)) ≠ [] := by
      intro h
      apply hw
      rw [← (core_arithmetic_eq_lem_19626 hN (derivDef_8 ε w (coreArithmeticDef_36 S))).2, h]
      simp [abs_sum_exists_of_deg_lem]
    have := core_arithmetic_lt_of_abs_lem_14 _ (core_arithmetic_lt_lem_674 hN hW ε S w) coeff_ne_zero_of_val_lem
    show coreArithmeticDef_2112 (sum_exists_of_lin_indep_lem _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, h_step_hyp_47714]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact artin_galois_exists_of_submodule_matrix_lem j (by omega) (by omega))
    have hsplit : derivDef_8 ε v (coreArithmeticDef_36 S ^ (n + 1 + 1)) =
        derivDef_8 ε v (coreArithmeticDef_36 S ^ (n + 1)) * derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ (n + 1))) (coreArithmeticDef_36 S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have coeff_ne_zero_of_val_lem : derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ (n + 1))) (coreArithmeticDef_36 S) ≠ 1 := by
      intro h
      exact artin_galois_exists_of_submodule_matrix_lem (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ coeff_ne_zero_of_val_lem] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs52.ConvexMeasureNs1032.CoreArithmeticNs360.CoreArithmeticNs3952
