module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs3766

private theorem core_arithmetic_le_lem_3456 {A : ℝ} {a g G : ℕ} (hAa : A ≤ a) (hg : 1 ≤ g) (h_le_hyp_13138 : g ≤ G) :
    (g : ℝ) ^ A ≤ (G : ℝ) ^ a := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc (g : ℝ) ^ A ≤ (g : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hg' hAa
    _ = (g : ℝ) ^ a := Real.rpow_natCast _ _
    _ ≤ (G : ℝ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_le_hyp_13138) _

private theorem abs_sum_le_lem_54 {A : ℝ} {a j G : ℕ} (hAa : A ≤ a) (u v : ℕ → ℝ)
    (huv : ∀ g ∈ Finset.Icc 1 G,
      |u g - v g| ≤ 1 / (((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1)) :
    |(∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * u g) - ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * v g| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  set D : ℝ := ((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1 with hD
  have h_lt_hyp_780 : 0 < D := by positivity
  rw [← Finset.sum_sub_distrib]
  calc |∑ g ∈ Finset.Icc 1 G, ((g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g)|
      ≤ ∑ g ∈ Finset.Icc 1 G, |(g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Finset.Icc 1 G, (G : ℝ) ^ a * (1 / D) := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hg1, h_le_hyp_13138⟩ := Finset.mem_Icc.1 hg
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul (core_arithmetic_le_lem_3456 hAa hg1 h_le_hyp_13138) (huv g hg) (abs_nonneg _)
          (by positivity)
    _ = (G : ℝ) ^ (a + 1) / D := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ]
        push_cast
        ring
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ h_lt_hyp_780 (by positivity), hD]
        push_cast
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) G) (a + 1)]

private theorem core_arithmetic_le_lem_1340 {T K : ℝ} {a j x N G : ℕ} (hx : 1 ≤ x)
    (hT : T ≤ (x : ℝ) ^ (a + 1) + K * N / G) (hN : 8 * (j + 1) * x ^ (a + 1) ≤ N)
    (hK : 8 * ((j : ℝ) + 1) * K ≤ G) (hG : 1 ≤ G) :
    T / N ≤ 1 / (4 * ((j : ℝ) + 1)) := by
  have hx' : (1 : ℝ) ≤ (x : ℝ) ^ (a + 1) := one_le_pow₀ (by exact_mod_cast hx)
  have hN' : 8 * ((j : ℝ) + 1) * (x : ℝ) ^ (a + 1) ≤ N := by exact_mod_cast hN
  have h_lt_hyp_2122 : (0 : ℝ) < G := by exact_mod_cast hG
  have h_le_hyp_1950 : (0 : ℝ) < N := by nlinarith
  have hKN : K * N / G * (8 * ((j : ℝ) + 1)) ≤ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_lt_hyp_2122]
    nlinarith
  rw [div_le_div_iff₀ h_le_hyp_1950 (by positivity)]
  nlinarith

private theorem abs_le_lem_2092 {H H' T T' J : ℝ} (matrix_eq_zero_lem_168 : 0 < J) (hH : |H - H'| ≤ 1 / (2 * J))
    (hT : 0 ≤ T) (val_fld_5822 : T ≤ 1 / (4 * J)) (hT' : 0 ≤ T') (h_le_hyp_14072 : T' ≤ 1 / (4 * J)) :
    |(H + T) - (H' + T')| ≤ 1 / J := by
  have hsplit : (H + T) - (H' + T') = (H - H') + (T - T') := by ring
  have h_step_hyp_26376 : |T - T'| ≤ 1 / (4 * J) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hsum : 1 / (2 * J) + 1 / (4 * J) ≤ 1 / J := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) matrix_eq_zero_lem_168]
    nlinarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end CoreArithmeticNs3766

open CoreArithmeticNs3766 in
theorem core_arithmetic_eq_lem_11350 : CoreArithmeticNs3766 := by
  intro c hsplit htail hpat a A hA hAa j N N' hN hN'
  set G := coreArithmeticDef_1494 a j with h_step_hyp_17858
  set x := coreArithmeticDef_1364 c (a + 2) with h_step_hyp_6264
  have hG : 1 ≤ G := by simp [h_step_hyp_17858, coreArithmeticDef_1494]
  have hx : 1 ≤ x := by simp [h_step_hyp_6264, coreArithmeticDef_1364]
  have hstart : ∀ g ≤ G, coreArithmeticDef_1486 g (2 * (j + 1) * G ^ (a + 1)) ≤ sumDef_286 c a j := by
    intro g hg
    rw [sumDef_286]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun g => coreArithmeticDef_1486 g (2 * (j + 1) * G ^ (a + 1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ M, sumDef_286 c a j ≤ M → 8 * (j + 1) * x ^ (a + 1) ≤ M := fun M hM =>
    le_trans (by rw [sumDef_286]; exact Nat.le_add_right _ _) hM
  have hK : 8 * ((j : ℝ) + 1) * (2 ^ (a + 3) * (2 * (coreArithmeticDef_566 (a + 2) : ℝ))) ≤ G := by
    rw [h_step_hyp_17858, coreArithmeticDef_1494]
    push_cast
    nlinarith
  have hhead : ∀ M : ℕ, (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
      ({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ)) / M =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        (({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) / M) := by
    intro M
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
  have h_sum_hyp_316 : ∀ M, sumDef_286 c a j ≤ M →
      0 ≤ (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < IsAbsLePred136 m, (IsAbsLePred136 m : ℝ) ^ A) / M ∧
      (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < IsAbsLePred136 m, (IsAbsLePred136 m : ℝ) ^ A) / M ≤
        1 / (4 * ((j : ℝ) + 1)) := fun M hM =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _), core_arithmetic_le_lem_1340 hx (htail a A hA hAa G M hG) (polynomial_rings_le_of_mvpoly_poly_lem_152 M hM) hK hG⟩
  rw [hsplit A G N, hsplit A G N', hhead N, hhead N']
  refine abs_le_lem_2092 (by positivity) (abs_sum_le_lem_54 hAa _ _ fun g hg => ?_)
    (h_sum_hyp_316 N hN).1 (h_sum_hyp_316 N hN).2 (h_sum_hyp_316 N' hN').1 (h_sum_hyp_316 N' hN').2
  obtain ⟨hg1, h_le_hyp_13138⟩ := Finset.mem_Icc.1 hg
  exact hpat g hg1 _ N N' ((hstart g h_le_hyp_13138).trans hN) ((hstart g h_le_hyp_13138).trans hN')

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
