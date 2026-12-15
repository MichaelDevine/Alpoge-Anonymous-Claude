module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardLe100

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_100 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (β : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc β (q α) (a α))
    (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.W.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact convex_measure_eq_lem_2438 _
  have h0 : core_arithmetic_prop_lem_1546 Finset.univ (fun _ : σ => (0 : w.W.M.F)) = 0 := by
    unfold core_arithmetic_prop_lem_1546
    exact hz _
  have hU : ∀ α, MatrixLinearNs1134 (X α) := fun α => ((convex_measure_iff_lem_316.mp hX).1 α)
  have hlip := sum_le_lem_206 Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.W.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (J α) (hU α)
  calc norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) = dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem artin_galois_prop_lem_1710 {T N k z ε β ζ val_fld_2002 δ artinGaloisDef_1328 : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T)
    (schemes_curves_mem_lem_272 : 1 ≤ k) (hk : k ≤ T) (h_step_hyp_21172 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N)
    (hβ : N ≤ β) (prop_fld_972 : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ val_fld_2002) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) * (10 * min val_fld_2002 (β * T) * √(k * z)) +
        (√N * (ζ + ((artinGaloisDef_1328 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * min val_fld_2002 (β * T) * √(k * z)) ≤
      N * k * (β / T + 400 * artinGaloisDef_1328 * ε * val_fld_2002 * √z) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_1528 : 1 ≤ T ^ 9 := one_le_pow₀ val_fld_5822
  have hN1 : 1 ≤ N := le_trans h_le_hyp_1528 hN
  have val_fld_4070 : 0 < N := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_mem_hyp_3552 : 0 ≤ β * T := by positivity
  set m := min val_fld_2002 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 h_mem_hyp_3552
  have hm1 : m ≤ val_fld_2002 := min_le_left _ _
  have matrix_linear_eq_zero_lem_508 : m ≤ β * T := min_le_right _ _
  have h_step_hyp_42646 : √(k * z) = √k * √z := Real.sqrt_mul core_arithmetic_exists_lem_758 z
  have h_step_hyp_58204 : √k * √k = k := Real.mul_self_sqrt core_arithmetic_exists_lem_758
  have h_step_hyp_4042 : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq val_fld_2864.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz h_step_hyp_21172 val_fld_2864.le
      _ = T ^ 2 := by ring
  have h_step_hyp_22566 : √N * √N = N := Real.mul_self_sqrt val_fld_4070.le
  have h_le_hyp_12578 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_sqrt_le_hyp_74 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have h_le_hyp_13316 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h_step_hyp_22566
  have h_le_hyp_3612 : 0 ≤ √T := Real.sqrt_nonneg T
  have h_step_hyp_51544 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_le_hyp_14874 : 0 ≤ √k := Real.sqrt_nonneg k
  have h_le_hyp_8870 : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have prop_fld_1244 : 0 ≤ δ := by rw [hδ]; positivity
  have h_step_hyp_48100 : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have h_le_hyp_11718 : 0 ≤ 10 * m * √(k * z) := by positivity
  have h_step_hyp_26376 : 10000 ≤ T ^ 2 := by nlinarith
  have h_eq_hyp_6070 : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) val_fld_4070.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt val_fld_2864.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have core_arithmetic_eq_lem_23628 : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * val_fld_2002 * √z := by
    rw [h_step_hyp_42646]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_step_hyp_58204]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * val_fld_2002 * √z := by
    rw [h_step_hyp_42646]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, h_step_hyp_58204]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have abs_eq_lem_1206 : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [h_step_hyp_22566]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_mem_hyp_26 : (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) ≤
      34 * N ^ 2 * δ * (10 * m * √(k * z)) := by
    have h1 : N * δ + √N * δ + 32 * N ^ 2 * δ ≤ 34 * N ^ 2 * δ := by
      have a1 : N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right hNN prop_fld_1244
      have a2 : √N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right (h_le_hyp_13316.trans hNN) prop_fld_1244
      linarith
    exact mul_le_mul_of_nonneg_right h1 h_le_hyp_11718
  have hD : 34 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have val_fld_5458 : 0 < T ^ 5 := by positivity
    have e1 : 34 * N ^ 2 * (1 / (N * T ^ 5)) = 34 * N / T ^ 5 := by field_simp
    rw [e1]
    have h3 : 34 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 34 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left h_step_hyp_48100 (by positivity)
    have h4 : 34 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ val_fld_5458 (by positivity)]
      have h_mem_hyp_2636 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) schemes_curves_mem_lem_272
      have val_fld_6406 : 1360 ≤ k * T ^ 2 := by linarith
      have h_le_hyp_4398 : 0 ≤ N * β * T ^ 3 := by positivity
      calc 34 * N * (10 * (β * T) * T) * (4 * T) = 1360 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right val_fld_6406 h_le_hyp_4398
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : N * k * β / (2 * T) + N * ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) * (10 * m * √(k * z)) +
        (√N * (ζ + ((artinGaloisDef_1328 + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      N * k * β / (2 * T) + (artinGaloisDef_1328 + 1) * (N * (ε * √k) * (10 * m * √(k * z))) +
        (artinGaloisDef_1328 + 1) * (√N * (ε * √k) * (10 * m * √(k * z))) + √N * ζ * (10 * m * √(k * z)) +
        (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hc0 : 0 ≤ artinGaloisDef_1328 + 1 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hc0
  have hB' := mul_le_mul_of_nonneg_left hB hc0
  have h_step_hyp_61424 : 0 ≤ 10 * N * k * ε * val_fld_2002 * √z := by positivity
  have h_subset_hyp_160 : 2 * ((artinGaloisDef_1328 + 1) * (10 * N * k * ε * val_fld_2002 * √z)) ≤ 40 * artinGaloisDef_1328 * (10 * N * k * ε * val_fld_2002 * √z) := by
    have h2 : 2 * (artinGaloisDef_1328 + 1) ≤ 40 * artinGaloisDef_1328 := by linarith
    calc 2 * ((artinGaloisDef_1328 + 1) * (10 * N * k * ε * val_fld_2002 * √z)) = (2 * (artinGaloisDef_1328 + 1)) * (10 * N * k * ε * val_fld_2002 * √z) := by
          ring
      _ ≤ 40 * artinGaloisDef_1328 * (10 * N * k * ε * val_fld_2002 * √z) := mul_le_mul_of_nonneg_right h2 h_step_hyp_61424
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp; ring
  have hrhs : N * k * (β / T + 400 * artinGaloisDef_1328 * ε * val_fld_2002 * √z) =
      N * k * β / T + 40 * artinGaloisDef_1328 * (10 * N * k * ε * val_fld_2002 * √z) := by ring
  rw [hrhs]
  linarith

theorem log_le_of_exp_lem_8 {N R T β G k ε δ artinGaloisDef_1328 : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T) (hc1 : 1 ≤ artinGaloisDef_1328)
    (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (h_mem_hyp_2032 : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (artinGaloisDef_1328 * R + 2)) ≤ (N * R * T) ^ 12 ∧
      2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) * Real.log (2 * (N * (artinGaloisDef_1328 * R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) * Real.log (2 * (N * (artinGaloisDef_1328 * R + 2)) / δ) ≤
        (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) + 5 * N * δ ≤ 4 * artinGaloisDef_1328 * (ε + 1 / T) * √(k * N) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_4070 : 0 < N := by linarith
  have h_step_hyp_14068 : 0 < R := by linarith
  have hc0 : 0 < artinGaloisDef_1328 := by linarith
  have hx1 : 100 ≤ N * R * T := by
    have : 1 * 1 * 100 ≤ N * R * T := by gcongr
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS0 : 0 < N * (artinGaloisDef_1328 * R + 2) := by positivity
  have hS : N * (artinGaloisDef_1328 * R + 2) ≤ 3 * (N * R * T) := by
    have h1 : artinGaloisDef_1328 * R ≤ T * R := mul_le_mul_of_nonneg_right h_card_hyp_30 h_step_hyp_14068.le
    have h2 : 2 ≤ 2 * (R * T) := by nlinarith
    nlinarith
  have prop_fld_1244 : 0 < δ := by rw [hδ]; positivity
  have h_le_hyp_6614 : N * R * T ≤ (N * R * T) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
  have hrange : 2 * (N * (artinGaloisDef_1328 * R + 2)) ≤ (N * R * T) ^ 12 := by
    have e : (N * R * T) ^ 12 = (N * R * T) ^ 11 * (N * R * T) := by ring
    rw [e]
    have : 6 ≤ (N * R * T) ^ 11 := by linarith
    nlinarith
  have h_eq_hyp_4880 : 2 * (N * (artinGaloisDef_1328 * R + 2)) / δ = 2 * (N * (artinGaloisDef_1328 * R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have diff_on_diff_exists_lem_8 : Real.log (2 * (N * (artinGaloisDef_1328 * R + 2)) / δ) ≤ 2 * (N * (artinGaloisDef_1328 * R + 2)) * (N * T ^ 5) := by
    rw [h_eq_hyp_4880]
    have hpos : 0 < 2 * (N * (artinGaloisDef_1328 * R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have h_step_hyp_4630 : 2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) * Real.log (2 * (N * (artinGaloisDef_1328 * R + 2)) / δ) ≤
      36 * (N ^ 4 * R ^ 2 * T ^ 8) := by
    have hc : 0 ≤ 2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) := by positivity
    calc 2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) * Real.log (2 * (N * (artinGaloisDef_1328 * R + 2)) / δ)
        ≤ 2 * N * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) * (2 * (N * (artinGaloisDef_1328 * R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hc
      _ = 4 * N ^ 2 * T ^ 5 * artinGaloisDef_1328 * (N * (artinGaloisDef_1328 * R + 2)) ^ 2 := by ring
      _ ≤ 4 * N ^ 2 * T ^ 5 * T * (3 * (N * R * T)) ^ 2 := by gcongr
      _ = 36 * (N ^ 4 * R ^ 2 * T ^ 8) := by ring
  have h_eq_hyp_6070 : 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ (N * R * T) ^ 12 := by
    have val_fld_5996 : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have h_le_hyp_668 : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have val_fld_1524 : 36 ≤ T ^ 4 := by
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    have h_le_hyp_11796 : N ^ 4 * R ^ 2 * T ^ 8 ≤ N ^ 12 * R ^ 12 * T ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul val_fld_5996 h_le_hyp_668 (by positivity) (by positivity)) (by positivity)
    calc 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ T ^ 4 * (N ^ 4 * R ^ 2 * T ^ 8) :=
          mul_le_mul_of_nonneg_right val_fld_1524 (by positivity)
      _ ≤ T ^ 4 * (N ^ 12 * R ^ 12 * T ^ 8) := mul_le_mul_of_nonneg_left h_le_hyp_11796 (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_mem_hyp_2032)]
    exact h_mem_hyp_2032
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨hrange, le_trans h_step_hyp_4630 h_eq_hyp_6070, le_trans h_step_hyp_4630 (le_trans h_eq_hyp_6070 hxL), ?_⟩
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul core_arithmetic_exists_lem_758]
  have h_le_hyp_3078 : 1 ≤ √(k * N) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have h_step_hyp_22566 : √N * √N = N := Real.mul_self_sqrt val_fld_4070.le
  have h_sqrt_le_hyp_74 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN
  have h_le_hyp_13316 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := h_step_hyp_22566
  have core_arithmetic_eq_lem_23628 : √N * δ + 5 * N * δ ≤ 6 * N * δ := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_13316 prop_fld_1244.le
    linarith
  have h_ne_zero_hyp_922 : 6 * N * δ = 6 / T ^ 5 := by rw [hδ]; field_simp
  have val_fld_5458 : 6 / T ^ 5 ≤ 4 / T := by
    rw [div_le_div_iff₀ (by positivity) val_fld_2864]
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
    nlinarith
  have h_le_hyp_2200 : 4 / T ≤ 4 * artinGaloisDef_1328 * (1 / T) * √(k * N) := by
    calc 4 / T = 4 * 1 * (1 / T) * 1 := by ring
      _ ≤ 4 * artinGaloisDef_1328 * (1 / T) * √(k * N) := by gcongr
  have h_le_hyp_5794 : 0 ≤ ε * √(k * N) := by positivity
  have h_step_hyp_60538 : (artinGaloisDef_1328 + 1) * (ε * √(k * N)) ≤ 4 * artinGaloisDef_1328 * (ε * √(k * N)) :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_5794
  calc √N * ((artinGaloisDef_1328 + 1) * (ε * √k) + δ) + 5 * N * δ
        = (artinGaloisDef_1328 + 1) * (ε * (√N * √k)) + (√N * δ + 5 * N * δ) := by ring
    _ ≤ (artinGaloisDef_1328 + 1) * (ε * √(k * N)) + 6 / T ^ 5 := by rw [hsq]; linarith
    _ ≤ 4 * artinGaloisDef_1328 * (ε * √(k * N)) + 4 * artinGaloisDef_1328 * (1 / T) * √(k * N) := by linarith
    _ = 4 * artinGaloisDef_1328 * (ε + 1 / T) * √(k * N) := by ring

end AnalyticZeroFree.Field.Quantitative
