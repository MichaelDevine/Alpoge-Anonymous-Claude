module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

namespace CombinatoricsGraphNs682

theorem combinatorics_graph_le_lem_2658 (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ} (hk : IsExpLePred8 h η β k) :
    (0 ≤ k ∧ k < logDef_50 η) ∧ CoreArithmeticNs130.IsExpLtPred6 η β k := by
  have hh := hN.h_pos; have hη := hN.val_fld_6058; have hβ := hN.val_fld_5168; have hβ' := hN.prop_fld_1198
  obtain ⟨h1, h2⟩ := hk
  unfold convexMeasureDef_756 at h1 h2
  unfold polynomial_rings_eq_lem_5404 at h2
  have e0 : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by linarith)
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hh
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · by_contra hc
    push_neg at hc
    have hk : (k : ℝ) ≤ 0 := by exact_mod_cast hc.le
    have : Real.exp (k * η) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hk hη.le)
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := by rw [lt_div_iff₀ hη]; exact h3
    unfold logDef_50
    rw [Int.lt_ceil]
    linarith

theorem combinatorics_graph_le_lem_3010 (hN : CombinatoricsGraphNs h η β r k₀) {k : ℤ} (hk : ¬IsExpLePred8 h η β k) {l : ℕ} {b : ℝ} (polynomial_rings_eq_lem_496 : 0 ≤ b)
    (hb1 : b ≤ 1) : convexMeasureDef_574 h β r b (r * b) l (polynomial_rings_eq_lem_5404 h η k) ≤ IsNormLtPred4 β r := by
  have hh := hN.h_pos; have hr := hN.prop_fld_2116; have hβ := hN.val_fld_5168; have hβ' := hN.prop_fld_1198
  have hη := hN.val_fld_6058; have val_fld_128 := hN.prop_fld_1322
  have ha := convex_measure_le_lem_3476 hh
  have hρ := convex_measure_lt_lem_146 (β := β) hr
  have hD : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have h_step_hyp_14068 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_step_hyp_38272 : 60 * (r : ℝ) ≤ β * convexMeasureDef_68 β r := by
    have := Nat.le_ceil (60 * (r : ℝ) / β)
    rw [div_le_iff₀ hβ] at this
    unfold convexMeasureDef_68
    linarith
  have hab : convexMeasureDef_756 h * b ≤ convexMeasureDef_756 h := mul_le_of_le_one_right ha.le hb1
  have hm1 := min_le_left (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k)
  have matrix_linear_eq_zero_lem_508 := min_le_right (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k)
  have h_mem_hyp_3830 : 6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 2 * polynomial_rings_eq_lem_5404 h η k ≤ 4 * convexMeasureDef_756 h - 2 * convexMeasureDef_756 h * β := by
    unfold IsExpLePred8 at hk
    rcases not_and_or.1 hk with polynomial_rings_le_of_mvpoly_poly_lem_152 | h_step_hyp_34514
    · push_neg at polynomial_rings_le_of_mvpoly_poly_lem_152
      have matrix_linear_eq_lem_5150 : Real.exp η ≤ 1 + 2 * η := by
        have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
        rw [abs_of_pos hη] at this
        linarith [le_abs_self (Real.exp η - 1)]
      have hμ1 : polynomial_rings_eq_lem_5404 h η k ≤ h * Real.exp (k * η) * (1 + 2 * η) := by
        unfold polynomial_rings_eq_lem_5404
        rw [show ((k : ℝ) + 1) * η = k * η + η by ring, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 (mul_pos hh (Real.exp_pos _)).le
      have h_le_hyp_15306 : h * Real.exp (k * η) * (1 + 2 * η) ≤ convexMeasureDef_756 h * (1 - β) * (1 + 2 * η) :=
        mul_le_mul_of_nonneg_right polynomial_rings_le_of_mvpoly_poly_lem_152.le (by linarith)
      have e1 := mul_le_mul_of_nonneg_left val_fld_128 ha.le
      have e2 : 0 ≤ convexMeasureDef_756 h * β * η := mul_nonneg (mul_nonneg ha.le hβ.le) hη.le
      nlinarith [mul_nonneg ha.le hβ.le]
    · push_neg at h_step_hyp_34514
      linarith
  have h_eq_hyp_322 : 3 * convexMeasureDef_756 h * b + max 0 (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k) ≤
      4 * convexMeasureDef_756 h - 2 * convexMeasureDef_756 h * β := by
    have := mul_le_mul_of_nonneg_left hβ' ha.le
    rcases le_total 0 (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k) with hc | hc
    · rw [max_eq_right hc]; linarith
    · rw [max_eq_left hc]; linarith
  have val_fld_2864 := le_max_left (0 : ℝ) (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k)
  unfold convexMeasureDef_574 IsNormLtPred4
  rw [div_le_div_iff₀ hD (by linarith)]
  generalize max 0 (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k) = T at h_eq_hyp_322 val_fld_2864 ⊢
  have e1 : T * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ T * ((convexMeasureDef_68 β r : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) val_fld_2864
  have e2 : (convexMeasureDef_68 β r : ℝ) / 2 * (3 * convexMeasureDef_756 h * b + T) ≤ (convexMeasureDef_68 β r : ℝ) / 2 * (4 * convexMeasureDef_756 h - 2 * convexMeasureDef_756 h * β) :=
    mul_le_mul_of_nonneg_left h_eq_hyp_322 (by linarith)
  have matrix_linear_eq_lem_9940 : convexMeasureDef_756 h * r * b ≤ convexMeasureDef_756 h * r := mul_le_of_le_one_right (mul_nonneg ha.le hr0) hb1
  have matrix_linear_eq_lem_662 : convexMeasureDef_756 h * (60 * r) ≤ convexMeasureDef_756 h * (β * convexMeasureDef_68 β r) := mul_le_mul_of_nonneg_left h_step_hyp_38272 ha.le
  have matrix_linear_eq_lem_8308 : 0 ≤ convexMeasureDef_756 h * β * convexMeasureDef_68 β r := mul_nonneg (mul_nonneg ha.le hβ.le) h_step_hyp_14068
  have hN' : 3 * convexMeasureDef_756 h * (r * b + convexMeasureDef_68 β r * b / 2) + T * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * convexMeasureDef_68 β r * convexMeasureDef_756 h := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℝ) ≤ 3 * convexMeasureDef_276 β r)]

theorem combinatorics_graph_le_lem_2174 (hN : CombinatoricsGraphNs h η β r k₀) :
    Real.toNNReal ((2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r)) ≤ 1 := by
  have hρ := convex_measure_lt_lem_146 (β := β) hN.prop_fld_2116
  have h_step_hyp_12360 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_step_hyp_14068 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_prod_mem_hyp_30 := mul_nonneg hN.val_fld_5168.le h_step_hyp_14068
  calc _ ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal ((div_le_one (by linarith)).2 (by rw [h_step_hyp_12360]; linarith))
    _ = 1 := Real.toNNReal_one

theorem combinatorics_graph_le_lem_2670 (hN : CombinatoricsGraphNs h η β r k₀) :
    (2 - 4 / 5 * β) * convexMeasureDef_68 β r / (3 * convexMeasureDef_276 β r) ≤ IsNormLtPred4 β r := by
  have h_prod_mem_hyp_30 := mul_nonneg hN.val_fld_5168.le (Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r))
  unfold IsNormLtPred4
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem combinatorics_graph_lt_lem_720 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) : (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hN.prop_fld_2116; omega)
  have hE : (0 : ℤ) ≤ logDef_50 η := by
    unfold logDef_50
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.val_fld_6058.le)
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · have hj' : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj
    simp only [CoreArithmeticNs130.primePrimeDef_36, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | exact le_rfl
      | exact zero_le _
      | exact zero_le_one
      | (exfalso; omega)
      | (apply Real.toNNReal_le_toNNReal; gcongr)
      | norm_num
  · simp only [CoreArithmeticNs130.primePrimeDef_36, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | exact zero_le_one
      | exact le_rfl
      | (calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
                (by have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
                    linarith)
            _ = 1 := Real.toNNReal_one)
  · have h_le_hyp_10940 : (r : ℝ) ≤ j := by exact_mod_cast hj
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [CoreArithmeticNs130.primePrimeDef_36, CoreArithmeticNs130.artinGaloisDef_26]
    split_ifs <;> first
      | (rw [Real.toNNReal_eq_zero,   sub_nonpos, one_le_div hr0]; linarith)
      | (exfalso; omega)
      | rfl
  · simp only [CoreArithmeticNs130.primePrimeDef_36] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h1 h2 h3
    all_goals first
      | exact absurd rfl coeff_ne_zero_of_val_lem
      | exact ⟨le_trans hN.prop_fld_1722 h1.1, h1.2⟩
      | exact ⟨h2.1, lt_of_lt_of_le h2.2 hE⟩

theorem combinatorics_graph_prop_of_sum_lem_46 (hh : 0 < h) (hr : 1 ≤ r) (b μ : ℝ) :
    ∑ l : Fin (convexMeasureDef_68 β r + 1), convexMeasureDef_574 h β r b (r * b) l μ =
      ∑ l : Fin (convexMeasureDef_68 β r + 1), ((convexMeasureDef_68 β r : ℝ) - (l : ℕ) + r) / convexMeasureDef_276 β r * b := by
  have ha := (convex_measure_le_lem_3476 hh).ne'
  have hρ := (convex_measure_lt_lem_146 (β := β) hr).ne'
  have hs : ∑ l : Fin (convexMeasureDef_68 β r + 1), ((convexMeasureDef_68 β r : ℝ) / 2 - (l : ℕ)) = 0 := by
    have hG := Finset.sum_range_id_mul_two (convexMeasureDef_68 β r + 1)
    rw [Nat.add_sub_cancel] at hG
    have hF := Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (convexMeasureDef_68 β r + 1)
    have hG' : (∑ l : Fin (convexMeasureDef_68 β r + 1), ((l : ℕ) : ℝ)) * 2 = ((convexMeasureDef_68 β r : ℝ) + 1) * convexMeasureDef_68 β r := by
      rw [hF]
      have hc := congrArg (Nat.cast (R := ℝ)) hG
      push_cast at hc
      linear_combination hc
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  simp only [convexMeasureDef_574]
  generalize max 0 (6 * min (convexMeasureDef_756 h * b) μ - 3 * convexMeasureDef_756 h * b - 2 * μ) = T
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc _ = ∑ l : Fin (convexMeasureDef_68 β r + 1),
        (T / (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) - b / convexMeasureDef_276 β r) * ((convexMeasureDef_68 β r : ℝ) / 2 - (l : ℕ)) :=
        Finset.sum_congr rfl fun l _ => by field_simp; ring
    _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]

end CombinatoricsGraphNs682

end ArtinDedekindLSeries.CutOutInWeight

