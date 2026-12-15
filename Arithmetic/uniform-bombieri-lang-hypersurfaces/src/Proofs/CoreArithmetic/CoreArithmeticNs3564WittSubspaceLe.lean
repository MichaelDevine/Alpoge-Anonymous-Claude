module
public import Proofs.CoreArithmetic.CoreArithmeticNs2862CoreArithmetic1938
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2862CombinatoricsGraphEq
public import Proofs.AbelianHeights.CoreArithmeticNs2862AbelianHeights678
public import Proofs.CoreArithmetic.CoreArithmeticNs2862AbsLe880
public import Proofs.CoreArithmetic.CoreArithmeticNs2862CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2862NormLe620
public import Proofs.AbelianHeights.CoreArithmeticNs2862ZmodMem2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2862CombinatoricsGraphEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2862NormAbsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2862CoreArithmeticNe
public import Proofs.CoreArithmetic.CoreArithmeticNs2862CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2862CoreArithmeticNePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2862SumEqMatrix

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

open Real CoreArithmeticNs2862

namespace CoreArithmeticNs1338

private lemma witt_subspace_le_lem_780 {l T : ℝ} (hl : 10 ^ 8 ≤ l) (hT : l ^ 15 ≤ T) :
    192 * l ^ 9 ≤ T ∧ 10 ^ 8 * l ≤ T := by
  have h1 : 1 ≤ l := by linarith
  have core_arithmetic_eq_lem_23628 : (192 : ℝ) ≤ l ^ 6 := by
    calc (192 : ℝ) ≤ (10 ^ 8) ^ 6 := by norm_num
      _ ≤ l ^ 6 := by gcongr
  have h_step_hyp_27294 : (10 : ℝ) ^ 8 ≤ l ^ 14 := le_trans hl (le_self_pow₀ h1 (by norm_num))
  have h0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_⟩
  · calc 192 * l ^ 9 ≤ l ^ 6 * l ^ 9 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  · calc 10 ^ 8 * l ≤ l ^ 14 * l := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT

private lemma core_arithmetic_le_lem_3118 {p T : ℕ} {l : ℝ} (matrix_linear_eq_lem_8968 : (p : ℝ) ≤ exp (l / 100)) (h_prime_mem_hyp_6 : T ≤ p ^ 2) :
    (T : ℝ) ≤ exp (l / 50) := by
  calc (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_prime_mem_hyp_6
    _ ≤ exp (l / 100) ^ 2 := by gcongr
    _ = exp (l / 50) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma core_arithmetic_le_lem_6104 {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ exp x := Real.one_le_exp hx
  rw [Real.exp_add]
  nlinarith

private lemma core_arithmetic_le_lem_2506 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (matrix_linear_eq_lem_8968 : (p : ℝ) ≤ exp (l / 100)) (h_lt_hyp_628 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : polynomialRingsDef_716 p N T l w ≤ exp (302 * T) := by
  obtain ⟨-, h_norm_hyp_30⟩ := witt_subspace_le_lem_780 hl hT
  have h_le_hyp_6776 : (p : ℝ) ^ 4 ≤ exp (l / 25) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (l / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hN : (N : ℝ) ≤ exp (l / 25) := le_trans (by exact_mod_cast h_lt_hyp_628) h_le_hyp_6776
  have h_eq_hyp_6708 : (p : ℝ) / w ≤ exp (l / 50) := by
    rw [div_eq_mul_inv]
    calc (p : ℝ) * w⁻¹ ≤ exp (l / 100) * exp (l / 100) := by gcongr
      _ = exp (l / 50) := by rw [← Real.exp_add]; ring_nf
  have h_step_hyp_50432 : (2 : ℝ) ^ T ≤ exp T := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by gcongr
      _ = exp T := by rw [← Real.exp_nat_mul]; ring_nf
  have hQ : 0 ≤ l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) := by
    have : 0 ≤ l := by linarith
    positivity
  unfold polynomialRingsDef_716
  calc (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) * ((p / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1
      ≤ exp (l / 25) * (exp (l / 25) * exp T * exp l) *
          (exp (l / 50) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1 := by gcongr
    _ = exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2)) + 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
    _ ≤ exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) + 1) :=
        core_arithmetic_le_lem_6104 hQ
    _ ≤ exp (302 * T) := by
        apply Real.exp_le_exp.mpr
        have e : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
        rw [e]
        nlinarith

private lemma core_arithmetic_le_lem_1304 {l : ℝ} {T : ℕ} (hl : 1 ≤ l) (hT : 3 ≤ (T : ℝ)) :
    (abelianHeightsDef_318 l T : ℝ) ≤ 3 * T ∧ 2 * (l ^ 2 * T) ≤ abelianHeightsDef_318 l T * l ^ 7 := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have hx0 : 0 ≤ l ^ 2 * T / l ^ 7 := by positivity
  have h_step_hyp_16180 : l ^ 2 * T / l ^ 7 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ hl (by norm_num)
    have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil (l ^ 2 * T / l ^ 7)
  unfold abelianHeightsDef_318
  push_cast
  refine ⟨by linarith, ?_⟩
  have e : l ^ 2 * T / l ^ 7 * l ^ 7 = l ^ 2 * T := div_mul_cancel₀ _ (by positivity)
  have h7 : 0 ≤ l ^ 7 := by positivity
  nlinarith

private lemma core_arithmetic_le_lem_4864 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (matrix_linear_eq_lem_8968 : (p : ℝ) ≤ exp (l / 100)) (h_lt_hyp_628 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : expDef_60 p N T l w ≤ exp (-(3 / 2 * (l ^ 2 * T))) := by
  obtain ⟨-, h_norm_hyp_30⟩ := witt_subspace_le_lem_780 hl hT
  have val_fld_5644 : (3 : ℝ) ≤ T := by nlinarith
  obtain ⟨hn3, hnl⟩ := core_arithmetic_le_lem_1304 (by linarith : (1 : ℝ) ≤ l) val_fld_5644
  have hM := core_arithmetic_le_lem_2506 hl hw hwl matrix_linear_eq_lem_8968 h_lt_hyp_628 hT
  have prop_fld_1538 : 0 ≤ polynomialRingsDef_716 p N T l w := by unfold polynomialRingsDef_716; positivity
  have h_step_hyp_45116 : (T : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have h_le_hyp_12532 : (1800 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (610 : ℝ) ≤ l ^ 2 := by nlinarith
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have hpi : 3 * (2 * (l ^ 2 * T)) ≤ π * abelianHeightsDef_318 l T * l ^ 7 := by
    have := Real.pi_gt_three
    have h0 : 0 ≤ 2 * (l ^ 2 * T) := by positivity
    nlinarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ abelianHeightsDef_318 l T := by positivity
  have t1 : 5 * ((2 * T : ℕ) : ℝ) * (60 * abelianHeightsDef_318 l T * exp (-(3 * l ^ 2 * T))) ≤
      exp (3 * T - 3 * (l ^ 2 * T)) := by
    push_cast
    calc 5 * (2 * (T : ℝ)) * (60 * abelianHeightsDef_318 l T * exp (-(3 * l ^ 2 * T)))
        ≤ 5 * (2 * T) * (60 * (3 * T) * exp (-(3 * l ^ 2 * T))) := by gcongr
      _ = 1800 * T * T * exp (-(3 * l ^ 2 * T)) := by ring
      _ ≤ exp T * exp T * exp T * exp (-(3 * l ^ 2 * T)) := by gcongr
      _ = exp (3 * T - 3 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have t2 : 5 * ((2 * T : ℕ) : ℝ) * (30 * polynomialRingsDef_716 p N T l w *
      exp (-π * abelianHeightsDef_318 l T * l ^ 7)) ≤ exp (304 * T - 6 * (l ^ 2 * T)) := by
    push_cast
    have h_lt_hyp_26 : (300 : ℝ) ≤ exp T := by linarith
    have he : exp (-π * abelianHeightsDef_318 l T * l ^ 7) ≤ exp (-(6 * (l ^ 2 * T))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc 5 * (2 * (T : ℝ)) * (30 * polynomialRingsDef_716 p N T l w * exp (-π * abelianHeightsDef_318 l T * l ^ 7))
        = 300 * T * polynomialRingsDef_716 p N T l w * exp (-π * abelianHeightsDef_318 l T * l ^ 7) := by ring
      _ ≤ exp T * exp T * exp (302 * T) * exp (-(6 * (l ^ 2 * T))) := by gcongr
      _ = exp (304 * T - 6 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have matrix_linear_le_lem_2088 : 4 * polynomialRingsDef_716 p N T l w * exp (-l ^ 2) ^ (2 * T) ≤
      exp (303 * T - 2 * (l ^ 2 * T)) := by
    have h4 : (4 : ℝ) ≤ exp T := by linarith
    calc 4 * polynomialRingsDef_716 p N T l w * exp (-l ^ 2) ^ (2 * T)
        ≤ exp T * exp (302 * T) * exp (-l ^ 2) ^ (2 * T) := by gcongr
      _ = exp (303 * T - 2 * (l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have e1 : exp (3 * T - 3 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : exp (304 * T - 6 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have matrix_linear_eq_lem_9940 : exp (303 * T - 2 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (3 : ℝ) ≤ exp T := by linarith
  unfold expDef_60
  calc 5 * ((2 * T : ℕ) : ℝ) * (60 * abelianHeightsDef_318 l T * exp (-(3 * l ^ 2 * T)) +
        30 * polynomialRingsDef_716 p N T l w * exp (-π * abelianHeightsDef_318 l T * l ^ 7)) +
        4 * polynomialRingsDef_716 p N T l w * exp (-l ^ 2) ^ (2 * T)
      ≤ 3 * exp (304 * T - 2 * (l ^ 2 * T)) := by rw [mul_add]; linarith
    _ ≤ exp T * exp (304 * T - 2 * (l ^ 2 * T)) := by gcongr
    _ = exp (305 * T - 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(3 / 2 * (l ^ 2 * T))) := Real.exp_le_exp.mpr (by nlinarith)

private theorem core_arithmetic_eq_lem_17128 : IsExpLePred4 := by
  intro p N T l w hp hl hw hwl matrix_linear_eq_lem_8968 h_norm_hyp_30 h_prime_mem_hyp_6 h_lt_hyp_628
  obtain ⟨h_le_hyp_2308, h_mem_hyp_4216⟩ := witt_subspace_le_lem_780 hl h_norm_hyp_30
  have h_step_hyp_45116 := core_arithmetic_le_lem_3118 matrix_linear_eq_lem_8968 h_prime_mem_hyp_6
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_5644 : (3 : ℝ) ≤ T := by nlinarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  obtain ⟨hn3, -⟩ := core_arithmetic_le_lem_1304 (by linarith : (1 : ℝ) ≤ l) val_fld_5644
  have matrix_linear_eq_lem_5150 : 3 * exp (l / 50) ≤ exp (l ^ 2) := by
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 3 * exp (l / 50) ≤ exp 2 * exp (l / 50) := by gcongr
      _ = exp (2 + l / 50) := (Real.exp_add _ _).symm
      _ ≤ exp (l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hn : (0 : ℝ) < abelianHeightsDef_318 l T := by unfold abelianHeightsDef_318; positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hn (by linarith)
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.add_one_le_exp (l ^ 2)])
  · intro k hk
    have hE := core_arithmetic_le_lem_4864 hl hw hwl matrix_linear_eq_lem_8968 h_lt_hyp_628 h_norm_hyp_30
    have h_step_hyp_4904 : 0 ≤ expDef_60 p N T l w := by
      unfold expDef_60 polynomialRingsDef_716; positivity
    have h_mem_hyp_2636 : k ≤ T := hk.le
    have hfac : (k.factorial : ℝ) ≤ exp (T * (l / 50)) := by
      have h1 : k.factorial ≤ T ^ T := le_trans (Nat.factorial_le_pow k)
        (le_trans (Nat.pow_le_pow_left h_mem_hyp_2636 k) (Nat.pow_le_pow_right (by omega) h_mem_hyp_2636))
      calc (k.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast h1
        _ ≤ exp (l / 50) ^ T := by gcongr
        _ = exp (T * (l / 50)) := by rw [← Real.exp_nat_mul]
    have h_step_hyp_36446 : (0 : ℝ) < 8 * l := by positivity
    have hσ : exp (-(T : ℝ)) ≤ ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 := by
      rw [Real.rpow_def_of_pos h_step_hyp_36446, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have diff_on_diff_exists_lem_8 : Real.log (8 * l) ≤ 8 * l := by
        linarith [Real.log_le_sub_one_of_pos h_step_hyp_36446]
      have h_dvd_hyp_98 : 0 ≤ 12 * l * l ^ 7 := by positivity
      have hm : Real.log (8 * l) * (12 * l * l ^ 7) ≤ 8 * l * (12 * l * l ^ 7) := by gcongr
      have e : 8 * l * (12 * l * l ^ 7) = 96 * l ^ 9 := by ring
      push_cast
      nlinarith
    have hR : exp (-(l ^ 2 + l)) ≤ expDef_12 p T l := by
      unfold expDef_12
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have val_fld_5822 : (T : ℝ) + 1 ≤ exp 1 * exp (l / 50) := by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ l / 50)]
      calc exp (-(l ^ 2 + l)) * (p * (T + 1) * exp (l / 100))
          ≤ exp (-(l ^ 2 + l)) * (exp (l / 100) * (exp 1 * exp (l / 50)) * exp (l / 100)) := by
            gcongr
        _ = exp (-l ^ 2 + (1 + l / 25 - l)) := by simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h_mem_hyp_4110 : exp (-((l ^ 2 + l) * T)) ≤ expDef_12 p T l ^ k := by
      have polynomial_rings_eq_lem_774 : exp (-(l ^ 2 + l)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc exp (-((l ^ 2 + l) * T)) = exp (-(l ^ 2 + l)) ^ T := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-(l ^ 2 + l)) ^ k := pow_le_pow_of_le_one (by positivity) polynomial_rings_eq_lem_774 h_mem_hyp_2636
        _ ≤ expDef_12 p T l ^ k := by gcongr
    have hpos : 0 < ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_12 p T l ^ k :=
      lt_of_lt_of_le (by positivity) (mul_le_mul hσ h_mem_hyp_4110 (by positivity) (by positivity))
    rw [div_lt_iff₀ hpos]
    have key : T * (l / 50) - 3 / 2 * (l ^ 2 * T) < -(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T := by
      have h : 0 < 2 / 5 * l ^ 2 - 51 / 50 * l - 1 := by nlinarith
      nlinarith [mul_pos h val_fld_2864]
    calc (k.factorial : ℝ) * expDef_60 p N T l w
        ≤ exp (T * (l / 50)) * exp (-(3 / 2 * (l ^ 2 * T))) :=
          mul_le_mul hfac hE h_step_hyp_4904 (by positivity)
      _ = exp (T * (l / 50) - 3 / 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
      _ < exp (-(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T) := Real.exp_lt_exp.mpr key
      _ = exp (-(l ^ 2 * T / 10)) * (exp (-(T : ℝ)) * exp (-((l ^ 2 + l) * T))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ exp (-(l ^ 2 * T / 10)) * (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_12 p T l ^ k) := by
          gcongr

end CoreArithmeticNs1338

theorem core_arithmetic_eq_lem_1972 : CoreArithmeticNs1338 :=
  core_arithmetic_prop_lem_1938 combinatorics_graph_eq_lem_2078 zmod_eq_lem_974
    core_arithmetic_eq_lem_954 core_arithmetic_eq_lem_7296 core_arithmetic_le_lem_2220 abelian_heights_eq_lem_2768
    abs_le_lem_2306 norm_abs_le_lem_74 core_arithmetic_eq_lem_22232 core_arithmetic_lt_lem_276
    CoreArithmeticNs1338.core_arithmetic_eq_lem_17128 norm_lt_lem_28 core_arithmetic_eq_lem_5734

end Corollaries.CoreArithmeticNs3564
