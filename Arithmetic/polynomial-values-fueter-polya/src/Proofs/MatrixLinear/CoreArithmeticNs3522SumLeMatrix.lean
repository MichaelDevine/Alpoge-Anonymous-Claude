module
public import Proofs.CoreArithmetic.CoreArithmeticNs3522Count2

@[expose] public section

namespace CoreArithmeticNs3522

theorem sum_le_of_matrix_det_lem_4 {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : g.det = 1)
    (hc₀ : IsUnit (g 1 0)) {T : ℕ} (s : Finset ℕ)
    (hs : ∀ c ∈ s, 2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = g 1 0) :
    ∑ c ∈ s, cardZmodZmodDef p c (g 0 0) (g 1 1) ≤ count_2 p g T := by
  classical
  unfold count_2 cardZmodZmodDef
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun x => ![![(x.2.1 : ℤ), ((x.2.1 * x.2.2 - 1) / x.1 : ℕ)], ![(x.1 : ℤ), (x.2.2 : ℤ)]]) ?_ ?_
  · rintro ⟨c, a, d⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hcs, ⟨ha, hd⟩, absDef_164, core_arithmetic_prop_lem_2528, htd⟩ := hx
    obtain ⟨norm_le_lem_26, h_card_hyp_30, hcg⟩ := hs c hcs
    have matrix_det_le_of_cont_lem : 1 ≤ a * d := by
      rcases Nat.eq_zero_or_pos (a * d) with h | h
      · rw [h] at absDef_164
        have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp absDef_164
        have h2 := Nat.le_of_dvd Nat.one_pos h1
        omega
      · exact h
    have hdvd : c ∣ a * d - 1 := (Nat.modEq_iff_dvd' matrix_det_le_of_cont_lem).mp absDef_164.symm
    set b := (a * d - 1) / c with hb
    have hcb : c * b = a * d - 1 := Nat.mul_div_cancel' hdvd
    have hbc : b < c := by
      by_contra h
      have h1 : c * c ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_not_lt h)
      have h2 : a * d < c * c := Nat.mul_lt_mul'' ha hd
      omega
    have h_step_hyp_47588 : (b : ZMod p) = g 0 1 := by
      have h1 : ((c * b : ℕ) : ZMod p) = ((a * d - 1 : ℕ) : ZMod p) := by rw [hcb]
      push_cast [Nat.cast_sub matrix_det_le_of_cont_lem] at h1
      rw [hcg, core_arithmetic_prop_lem_2528, htd] at h1
      have diff_det_eq_of_matrix_lem_6 := hg
      rw [Matrix.det_fin_two] at diff_det_eq_of_matrix_lem_6
      apply hc₀.mul_left_cancel
      rw [h1, ← diff_det_eq_of_matrix_lem_6]
      ring
    have h_eq_hyp_5670 : ((c * b : ℕ) : ℤ) = ((a * d - 1 : ℕ) : ℤ) := by rw [hcb]
    push_cast [Nat.cast_sub matrix_det_le_of_cont_lem] at h_eq_hyp_5670
    beta_reduce
    rw [← hb, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · change Matrix.det !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] = 1
      rw [Matrix.det_fin_two_of]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [core_arithmetic_prop_lem_2528, htd, hcg, h_step_hyp_47588]
  · rintro ⟨c, a, d⟩ _ ⟨c', a', d'⟩ _ h
    have h_step_hyp_48100 := congrFun (congrFun h 1) 0
    have h_step_hyp_49946 := congrFun (congrFun h 0) 0
    have h_step_hyp_13094 := congrFun (congrFun h 1) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at h_step_hyp_48100 h_step_hyp_49946 h_step_hyp_13094
    subst h_step_hyp_48100 h_step_hyp_49946 h_step_hyp_13094
    rfl

end CoreArithmeticNs3522
