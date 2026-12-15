import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Arithmetic2.EffectiveAbcEngine

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (ConvexMeasureNs106)

private def wittSubspaceDef_310 {ι : Type} (dep : ι → ℕ) : ConvexMeasureNs106 dep ≃ Σ l, Fin (dep l) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun s := ⟨(s.1, s.2), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_eq_lem_504 {ι : Type} [Fintype ι] (dep : ι → ℕ) :
    Fintype.card (ConvexMeasureNs106 dep) = ∑ l, dep l := by
  rw [Fintype.card_congr (wittSubspaceDef_310 dep), Fintype.card_sigma]
  simp

private theorem sum_mem_lem_1994 {ι : Type} [Fintype ι] (dep : ι → ℕ) (g : ℕ → ℝ) :
    ∑ β : ConvexMeasureNs106 dep, g β.1.2 = ∑ l, ∑ j ∈ Finset.range (dep l), g j := by
  refine (Fintype.sum_equiv (wittSubspaceDef_310 dep) _ (fun s => g s.2.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp [Fin.sum_univ_eq_sum_range (fun j => g j)]

private theorem abs_le_lem_2084 (n : ℕ) : (harmonic n : ℝ) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : ((n : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have h3 : Real.log n < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 := Real.log_two_lt_d9
  have h5 := harmonic_le_one_add_log n
  push_cast at h3
  have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

private theorem exp_le_lem_344 (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ 2 ^ m := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h m

private theorem exp_exists_lem_6 (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ two_pos.le h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_le_lem_520 (m b : ℕ) (hb : b ≤ m) :
    6 * (b : ℝ) ≤ Real.exp (((coreArithmeticDef_2584 m : ℕ) - 1 : ℝ) ^ 2 / 4) := by
  set s := Nat.sqrt (Nat.log 2 (6 * m) + 1)
  have hs : Nat.log 2 (6 * m) + 1 < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  have core_arithmetic_eq_lem_23628 : 6 * m < 2 ^ (Nat.log 2 (6 * m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have deriv_coeff_nat_deg_le_lem_6 : 6 * b ≤ 2 ^ ((s + 1) ^ 2) :=
    (Nat.mul_le_mul_left 6 hb).trans (core_arithmetic_eq_lem_23628.le.trans (Nat.pow_le_pow_right two_pos hs.le))
  have heq : (((coreArithmeticDef_2584 m : ℕ) - 1 : ℝ) ^ 2 / 4) = (((s + 1) ^ 2 : ℕ) : ℝ) := by
    simp only [coreArithmeticDef_2584]
    push_cast
    ring
  rw [heq]
  calc 6 * (b : ℝ) ≤ ((2 ^ ((s + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast deriv_coeff_nat_deg_le_lem_6
    _ ≤ _ := by
      have h := exp_exists_lem_6 ((s + 1) ^ 2)
      push_cast at h ⊢
      exact h

theorem combinatorics_graph_eq_lem_886 : ExpCardStruct := by
  intro ι _ dep n c E a b F coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hc hE ha hb hF
  obtain ⟨l₀⟩ := coeff_ne_zero_of_val_lem
  set A := coreArithmeticDef_2584 (c * n)
  set B := Fintype.card (ConvexMeasureNs106 dep) with h_step_hyp_21066
  set L := Nat.log 2 n
  have hn : 1 ≤ n := lt_of_lt_of_le (h_lin_indep_not_hyp l₀).1 (h_lin_indep_not_hyp l₀).2
  have hc₁ : 1 ≤ c := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨l₀⟩) hc
  have h_step_hyp_46852 : B = ∑ l, dep l := card_eq_lem_504 dep
  have core_arithmetic_mem_lem_832 : 1 ≤ c * n := Nat.mul_le_mul hc₁ hn
  have hB : B ≤ c * n := by
    rw [h_step_hyp_46852]
    calc ∑ l, dep l ≤ ∑ _l : ι, n := Finset.sum_le_sum fun l _ => (h_lin_indep_not_hyp l).2
      _ = Fintype.card ι * n := by simp
      _ ≤ c * n := Nat.mul_le_mul_right _ hc
  have hB₁ : 1 ≤ B := by
    rw [h_step_hyp_46852]
    exact lt_of_lt_of_le (h_lin_indep_not_hyp l₀).1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
  have hA : 3 ≤ A := Nat.le_add_left 3 _
  subst ha hb hF
  refine ⟨by exact_mod_cast hA, exp_le_lem_520 _ _ hB, ?_, ?_⟩
  · set X := c * (L + 2) * n ^ 2 * A ^ 2
    set Q := 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4
    have h_eq_hyp_1298 : coreArithmeticDef_2604 c n E = 4 * 2 ^ X * Q ^ (c * n) := rfl
    have hQ : 0 < Q := by
      simp only [Q]
      apply Nat.pos_of_ne_zero
      simp
      omega
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_lt_hyp_1470 : (0 : ℝ) < B := by exact_mod_cast hB₁
    have h_ne_zero_hyp_1938 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hEpos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
    have hB0 := h_lt_hyp_1470.ne'
    have h_ne_zero_hyp_1368 := h_ne_zero_hyp_1938.ne'
    have core_arithmetic_le_lem_1142 := hnpos.ne'
    have h_step_hyp_4904 := hEpos.ne'
    set K : ℝ := ((1 / (E : ℝ) / (2 * (B : ℝ))) ^ 2 / ((n : ℝ) * (A : ℝ))) ^ 2 with h_step_hyp_26958
    have hK : ∀ j : ℕ, j + 1 ≤ n → 1 / (Q : ℝ) ≤ K / (8 * ((j : ℝ) + 1)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have h_discr_finrank_eq_hyp_2 : (B : ℝ) ≤ c * n := by exact_mod_cast hB
      have hD : K / (8 * ((j : ℝ) + 1)) =
          1 / (128 * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        rw [h_step_hyp_26958]
        field_simp
        ring
      rw [hD]
      apply one_div_le_one_div_of_le
      · have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h_lt_hyp_1470 4))
          (pow_pos hEpos 4)) (pow_pos hnpos 2)) (pow_pos h_ne_zero_hyp_1938 2)) this
      calc (128 : ℝ) * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)
          ≤ 128 * ((c : ℝ) * n) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * n := by gcongr
        _ = (Q : ℝ) := by simp only [Q]; push_cast; ring
    have mvpoly_poly_tot_deg_le_lem_206 : (1 / (Q : ℝ)) ^ (c * n) ≤ ∏ β : ConvexMeasureNs106 dep, K / (8 * ((β.1.2 : ℝ) + 1)) := by
      calc (1 / (Q : ℝ)) ^ (c * n) ≤ (1 / (Q : ℝ)) ^ B :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hQ').mpr (by exact_mod_cast hQ)) hB
        _ = ∏ _β : ConvexMeasureNs106 dep, 1 / (Q : ℝ) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ =>
            hK β.1.2 (by have := β.2; have := (h_lin_indep_not_hyp β.1.1).2; omega)
    have hH : ∑ β : ConvexMeasureNs106 dep, 1 / ((β.1.2 : ℝ) + 1) ≤ c * (L + 2) := by
      refine (sum_mem_lem_1994 dep fun j : ℕ => 1 / ((j : ℝ) + 1)).trans_le ?_
      calc ∑ l, ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) ≤ ∑ _l : ι, ((L : ℝ) + 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1 : ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) = harmonic (dep l) := by
              simp [harmonic]
            rw [h1]
            refine (abs_le_lem_2084 _).trans ?_
            have h2 : Nat.log 2 (dep l) ≤ L := Nat.log_mono_right (h_lin_indep_not_hyp l).2
            have h3 : (Nat.log 2 (dep l) : ℝ) ≤ L := by exact_mod_cast h2
            linarith
        _ = Fintype.card ι * ((L : ℝ) + 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ c * (L + 2) := by
            have : (Fintype.card ι : ℝ) ≤ c := by exact_mod_cast hc
            gcongr
    have hsum : ∑ β : ConvexMeasureNs106 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1)) =
        -(((n : ℝ) * A) ^ 2 / 2) * ∑ β : ConvexMeasureNs106 dep, 1 / ((β.1.2 : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← div_div]
      ring
    have matrix_linear_eq_lem_5150 : ((2 : ℝ) ^ X)⁻¹ ≤
        Real.exp (∑ β : ConvexMeasureNs106 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) := by
      rw [hsum]
      have hX : (X : ℝ) = c * (L + 2) * n ^ 2 * A ^ 2 := by simp only [X]; push_cast; ring
      calc ((2 : ℝ) ^ X)⁻¹ ≤ (Real.exp ((X : ℝ) / 2))⁻¹ := by
            gcongr
            exact exp_le_lem_344 X
        _ = Real.exp (-((X : ℝ) / 2)) := (Real.exp_neg _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hX]
          have hnA : 0 ≤ ((n : ℝ) * A) ^ 2 / 2 := by positivity
          nlinarith [hH]
    have abs_eq_lem_1044 : expCardProdDef dep n A (1 / E) =
        Real.exp (∑ β : ConvexMeasureNs106 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) *
          (∏ β : ConvexMeasureNs106 dep, K / (8 * ((β.1.2 : ℝ) + 1))) / 2 := by
      unfold expCardProdDef
      rw [← h_step_hyp_21066, ← h_step_hyp_26958, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      ring
    rw [abs_eq_lem_1044, h_eq_hyp_1298]
    push_cast
    calc (2 : ℝ)
        = 4 * 2 ^ X * (Q : ℝ) ^ (c * n) * (((2 : ℝ) ^ X)⁻¹ * (1 / (Q : ℝ)) ^ (c * n) / 2) := by
          rw [one_div_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have h1 : B ^ 3 ≤ (c * n) ^ 4 :=
      (Nat.pow_le_pow_left hB 3).trans (Nat.pow_le_pow_right core_arithmetic_mem_lem_832 (by norm_num))
    have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h4 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
        (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := Nat.le_self_pow (by omega) _
    have core_arithmetic_eq_lem_23628 : 1 ≤ 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) := Nat.one_le_two_pow
    have key : 320 * B ^ 3 * n * A * E ^ 2 ≤ coreArithmeticDef_2604 c n E := by
      calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 4 * (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) := by
            calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 512 * (c * n) ^ 4 * n ^ 3 * A ^ 2 * E ^ 4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4
              _ = _ := by ring
        _ ≤ 4 * 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) *
              (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := by
            exact (Nat.mul_le_mul_left 4 (h5.trans (Nat.le_mul_of_pos_left _ core_arithmetic_eq_lem_23628))).trans_eq
              (mul_assoc _ _ _).symm
    exact_mod_cast key

end Arithmetic2.EffectiveAbcEngine
