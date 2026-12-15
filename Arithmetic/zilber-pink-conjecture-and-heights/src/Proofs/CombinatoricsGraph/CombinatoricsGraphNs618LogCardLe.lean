module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ArtinGalois2284
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree.CombinatoricsGraphNs230
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem log_card_le_of_zmod_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → towerBound → ZMod q)
    (hL : MatrixLinearNs1134 fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    log_card_sum_le_lem_82 hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem card_le_of_log_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → towerBound → ZMod q)
    (hL : MatrixLinearNs1134 fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (log_card_le_of_zmod_lem_6 L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem combinatorics_graph_eq_zero_lem_598 {A : MatrixLinearNs110} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).integrable_integral_eq_of_tendsto_lem = 0) (hF : F.integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 Finset.univ S ⊞₂ t • F).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, hF, mul_zero, add_zero]
  unfold core_arithmetic_prop_lem_1546
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, hS i, ih, add_zero]

theorem sqrt_prop_lem_12 (w : CombinatoricsGraphNs232) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (h_mem_hyp_2262 : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (h_step_hyp_21172 : 0 ≤ z) (h_eq_hyp_6356 : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (norm_le_lem_480 : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.ConvexMeasureNs14 (r • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have h_val_ne_zero_hyp_18 : 0 ≤ K * z := mul_nonneg (by linarith) h_step_hyp_21172
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt h_val_ne_zero_hyp_18
  have hM1 : 1 ≤ s + 1 := by linarith
  have h_exp_hyp_84 : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_step_hyp_49958 : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ val_fld_5822
  have h_lt_hyp_178 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ h_step_hyp_49958
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos h_lt_hyp_178 hr0
  have h_le_hyp_280 : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := CombinatoricsGraphNs232.ConvexMeasureNs14.smul w (artin_galois_prop_lem_1498 w IsConvexMeasureExistsPred82 hM1 hδr h_le_hyp_280 h_exp_hyp_84) r
  refine CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK h_eq_hyp_6356 h_step_hyp_21172 (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have h_step_hyp_14216 : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
    have h_le_hyp_15104 : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) h_step_hyp_49958
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ h_le_hyp_15104 hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem combinatorics_graph_le_lem_520 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem sum_le_lem_1500 {A : MatrixLinearNs110} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s S) ≤ ∑ k ∈ s, norm_integral_eq_of_measurable_lem (S k) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (combinatorics_graph_le_lem_520 _ _).trans (add_le_add le_rfl ih)

theorem combinatorics_graph_le_of_sqrt_card_lem {A : MatrixLinearNs110} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, norm_integral_eq_of_measurable_lem (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : norm_integral_eq_of_measurable_lem F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (h_step_hyp_21172 : 0 ≤ z) (h_eq_hyp_6356 : z ≤ T) (hT : 100 ≤ T) (norm_le_lem_480 : (r : ℝ) ≤ 2 * T ^ 3)
    (h_eq_hyp_8354 : (core_arithmetic_prop_lem_1546 Finset.univ S ⊞₂ (2 * r) • F).integrable_integral_eq_of_tendsto_lem = 0) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ S ⊞₂ (2 * r) • F).matrix_linear_eq_lem_3254 ≤ 10 * T ^ 4 * K := by
  rw [combinatorics_graph_eq_lem_3636 h_eq_hyp_8354]
  have val_fld_5822 : 1 ≤ T := by linarith
  have hsum : ∑ k, norm_integral_eq_of_measurable_lem (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, norm_integral_eq_of_measurable_lem (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h_sqrt_hyp_48 : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_abs_le_hyp_20 : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 val_fld_5822
  have hFn : norm_integral_eq_of_measurable_lem F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left h_eq_hyp_6356 (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have val_fld_5644 : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
  have val_fld_1524 : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right val_fld_5644 (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ S ⊞₂ (2 * r) • F) ≤ norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ S) + norm_integral_eq_of_measurable_lem ((2 * r) • F) := combinatorics_graph_le_lem_520 _ _
    _ = norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ S) + 2 * r * norm_integral_eq_of_measurable_lem F := by rw [convex_measure_eq_lem_6884]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (sum_le_lem_1500 _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * norm_integral_eq_of_measurable_lem F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (convex_measure_eq_zero_lem_728 _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end AnalyticZeroFree.CombinatoricsGraphNs230
