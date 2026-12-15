module

public import Proofs.ConvexMeasure.ConvexMeasureNs1202ExpMem2
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ExpAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1202ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq
import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem exp_sum_mem_lem_14 (g : CoreArithmeticNs2422) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.absDef_114 i := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.val_fld_6058)) g.val_fld_5168

private theorem exp_sum_mem_lem_12 {g : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ht : g.CoreArithmeticNs2604 a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.absDef_114 i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (exp_sum_mem_lem_14 g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (CoreArithmeticNs2422.disjoint_le_lem_14 g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem measurable_prop_lem_20 {g : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ht : g.CoreArithmeticNs2604 a) (m : ℕ) :
    Measurable (a m) := by
  rw [exp_sum_mem_lem_12 ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem sum_mem_lem_260 {g : CoreArithmeticNs2422} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.CoreArithmeticNs2604 (b i)) : g.CoreArithmeticNs2604 (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_6652 (hH : IsExpGaloisExistsPred) : ∀ c₀ h_step_hyp_55408 : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : CoreArithmeticNs3364, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ CoreArithmeticNs2922 c₀ sc' g S z ∧ CoreArithmeticNs2922 h_step_hyp_55408 sc' g S z ∧
      ∃ h_mem_hyp_2728 : ∀ α (l : Fin L), w.ConvexMeasureNs1206 sc' (q α) (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594,
      ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
        dist (w.zmodDef_132 N J X) (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.zmodDef_132 N (fun α => h_mem_hyp_2728 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, h_step_hyp_58720⟩ := exp_le_lem_168 hH
  intro c₀ h_step_hyp_55408
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + h_step_hyp_55408 + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + h_step_hyp_55408 + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ h_step_hyp_39358 J L val_fld_5668 hL2
  obtain ⟨⟨⟨h_ideal_eq_hyp_18, h_mem_hyp_2884⟩, hW⟩, h_le_hyp_10926, h_step_hyp_3496, hST, hnz, h_step_hyp_63368, h_step_hyp_52528, matrix_linear_eq_lem_5150, hη, h_cont_hyp_150⟩ := hM
  obtain ⟨h_eq_hyp_8676, h_step_hyp_33712, h_step_hyp_48622, h_le_hyp_3238, h_le_hyp_6904, h_step_hyp_9176, h_step_hyp_14452, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_6854 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_1694 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := h_le_hyp_6854 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_48622
  have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_step_hyp_61424 : (0 : ℝ) < g.β * sc.T := by linarith
  have h_le_hyp_286 : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le hβ) j
  have h_le_hyp_320 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg val_fld_2864.le r)
  have h_det_hyp_82 : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg h_ne_zero_hyp_1696 (pow_nonneg val_fld_2864.le r)) h_le_hyp_320 cF
  have h_step_hyp_98 : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ val_fld_5822 (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_step_hyp_8564 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (h_step_hyp_8564.trans (sc.computable_exists_lem_38 P hP).2)
  have h_log_hyp_74 : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg h_le_hyp_11368
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
    nlinarith [sc.log_le_fld_60]
  have h_step_hyp_37088 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) val_fld_5668
  have h_le_hyp_4022 : (0 : ℝ) < L := by linarith
  have h_le_hyp_12410 : 1 ≤ L := by exact_mod_cast h_step_hyp_37088
  have h_ne_zero_hyp_832 : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (h_le_hyp_6854 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have h_step_hyp_28892 : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 h_le_hyp_12410)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := h_ideal_eq_hyp_18.trans (inv_anti₀ (pow_pos val_fld_2864 r) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h_step_hyp_206 : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left val_fld_2864.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have h_le_hyp_7958 : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (div_le_div_of_nonneg_right hee val_fld_2864.le) 4)
  have h_eq_hyp_8132 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_hyp_61424.le k) (pow_nonneg val_fld_2864.le r))
            (mul_le_mul_of_nonneg_left (h_le_hyp_286 r) (pow_nonneg h_step_hyp_61424.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := h_le_hyp_6904
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60, artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846,
      polynomial_rings_le_lem_1844 := h_step_hyp_206, polynomial_rings_lt_lem_40 := inv_pos.2 (pow_pos val_fld_2864 r), tot_deg_le_lem_36 := h_le_hyp_7958, core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244, prop_fld_2020 := hτ',
      prop_fld_1558 := h_eq_hyp_8132 }
  have h_step_hyp_10188 : ∀ j, j ≤ c₀ + h_step_hyp_55408 → CoreArithmeticNs2922 j sc' g S z := fun j hj =>
    { exp_eventually_lem_18 := ⟨⟨inv_anti₀ (pow_pos val_fld_2864 j) (pow_le_pow_right₀ val_fld_5822 (by omega)), h_mem_hyp_2884⟩,
        (ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 (by omega) : ArtinGaloisNs1314 j sc g sc.T)⟩
      prop_fld_696 := h_le_hyp_10926, core_arithmetic_le_lem_4808 := h_step_hyp_3496, prop_fld_548 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, inj_le_lem_42 := hnz,
      log_le_fld_60 := h_step_hyp_63368, core_arithmetic_ne_lem_180 := h_step_hyp_52528, exp_le_of_log_lem_10 := matrix_linear_eq_lem_5150, prop_fld_1322 := hη,
      prop_fld_2206 := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_step_hyp_24042 : ∀ α (l : Fin L),
      ConvexMeasureNs1910 sc.n (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 ∧
      g.CoreArithmeticNs2604 (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 ∧
      ∀ m μ, (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ ≤ 1 := fun α l =>
    convex_measure_le_lem_2542 (J α).convex_measure_eq_lem_2594 (h_step_hyp_39358.tiles α) (hθ l)
  have hWr : ArtinGaloisNs1314 cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := h_det_hyp_82.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨h_eq_hyp_8676.trans (le_self_pow₀ val_fld_5822 (by omega)), h_step_hyp_33712.trans (le_self_pow₀ val_fld_5822 (by omega)), h_step_hyp_98.trans h_step_hyp_48622,
      hXm.trans h_le_hyp_3238, hXm.trans h_le_hyp_6904, h_step_hyp_9176, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := h_step_hyp_14452 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos val_fld_2864 r) cF) h_step_hyp_98
    gcongr
  have h_le_hyp_7098 : ∀ α (l : Fin L),
      Nonempty (w.ConvexMeasureNs1206 sc' (q α) (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594) := by
    intro α l
    have h_step_hyp_1286 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
      refine sc.prop_fld_2020.trans ((pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (h_ideal_eq_hyp_18.trans (inv_anti₀ (pow_pos (pow_pos val_fld_2864 r) cF) h_step_hyp_98))))
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact h_step_hyp_58720 w sc' g (sc.T ^ r) (le_self_pow₀ val_fld_5822 (by omega)) le_rfl hWr
      (h_det_hyp_82.trans (pow_le_pow_right₀ hX1 (by omega))) h_step_hyp_1286 h_mem_hyp_2884 _ (q α) (h_step_hyp_24042 α l).1 (h_step_hyp_24042 α l).2.1 (h_step_hyp_24042 α l).2.2
      ((mul_le_mul_of_nonneg_left (h_det_hyp_82.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (h_step_hyp_39358.artin_galois_le_lem_504 α))
      ((Real.log_le_iff_le_exp polynomial_rings_eq_lem_1442).1 (J α).log_le_fld_12)
  let h_mem_hyp_2728 : ∀ α (l : Fin L), w.ConvexMeasureNs1206 sc' (q α) (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 :=
    fun α l => (h_le_hyp_7098 α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg val_fld_2864.le r)) (by linarith)
  have h_lt_hyp_198 : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos val_fld_2864 r))
  have h_step_hyp_52960 : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le) val_fld_2864.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ val_fld_5822 (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos val_fld_2864 r) val_fld_2864]
    linarith
  have h_mem_hyp_1942 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le)
      (div_le_div_of_nonneg_right (hee.trans hee') val_fld_2864.le) 4)
  have h_le_hyp_3414 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg h_step_hyp_61424.le _) h_lt_hyp_198.le)
              (div_le_div_of_nonneg_left (pow_nonneg h_step_hyp_61424.le _) (inv_pos.2 (pow_pos val_fld_2864 r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_step_hyp_61424.le _) (pow_nonneg val_fld_2864.le _))
              (mul_le_mul_of_nonneg_left (h_le_hyp_286 r) (pow_nonneg h_step_hyp_61424.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := h_le_hyp_6904
    · rw [max_eq_left h]
      have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
      exact (pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 h_lt_hyp_198.le)
        (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 (hee.trans hee')) 20).trans sc.prop_fld_1558
  let h_step_hyp_3992 : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38,
      core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60, artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846, polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844.trans (le_max_left _ _),
      polynomial_rings_lt_lem_40 := h_lt_hyp_198, tot_deg_le_lem_36 := h_step_hyp_52960, core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244, prop_fld_2020 := h_mem_hyp_1942, prop_fld_1558 := h_le_hyp_3414 }
  have h_exists_hyp_88 : ∀ α, ∃ J' : w.ConvexMeasureNs1206 h_step_hyp_3992 (q α) (a α), J'.Y = (J α).Y := fun α =>
    CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α) (sc' := h_step_hyp_3992) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose IsMatrixAbsExistsPred8 h_step_hyp_21432 using h_exists_hyp_88
  have h_sum_lt_hyp_6 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((h_step_hyp_24042 α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ h_step_hyp_28892]
  have h_log_le_hyp_990 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (h_le_hyp_286 r) (pow_nonneg h_step_hyp_61424.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := h_le_hyp_3238
      _ ≤ sc.Y := h_le_hyp_11400
    exact (Real.log_le_log (mul_pos (pow_pos h_step_hyp_61424 k) (pow_pos val_fld_2864 r)) h1).trans h_log_hyp_74
  have h_step_hyp_45194 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have h_log_height_hyp_48 : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_le_hyp_4022.le h_ne_zero_hyp_832 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_log_height_hyp_48 (by norm_num)) val_fld_2864.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg val_fld_2864.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg h_step_hyp_61424.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ val_fld_5822 (by omega)).trans (h_le_hyp_286 _)) (pow_nonneg h_step_hyp_61424.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have h_mem_hyp_3848 : ∀ α, ∃ F : w.ConvexMeasureNs1206 h_step_hyp_3992 (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ),
      ∀ V, F.Y V = core_arithmetic_prop_lem_1546 Finset.univ fun l => (L : ℝ≥0)⁻¹ • (h_mem_hyp_2728 α l).Y V := by
    intro α
    exact CombinatoricsGraphNs232.convex_measure_prop_of_log_card_lem w (sc := h_step_hyp_3992) (Finset.univ : Finset (Fin L)) (N := L) (by simp) h_le_hyp_12410
      (fun l => (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (h_mem_hyp_2728 α l).toArtinGaloisNs814) (inv_pos.2 (pow_pos val_fld_2864 r)).le (fun l _ => (h_step_hyp_24042 α l).1)
      (fun l _ => (h_mem_hyp_2728 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast h_le_hyp_12410))
      (h_sum_lt_hyp_6 α) (inv_pos.2 (pow_pos val_fld_2864 r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg h_le_hyp_4022.le (inv_nonneg.2 (pow_nonneg val_fld_2864.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) h_log_le_hyp_990 (h_ne_zero_hyp_832.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) h_step_hyp_45194
      (J α).hat (J α).log_le_fld_12
  choose F hF using h_mem_hyp_3848
  have h_step_hyp_51708 : ∀ α, g.CoreArithmeticNs2604 (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ) := fun α =>
    sum_mem_lem_260 Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (h_step_hyp_24042 α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := sum_le_lem_1282 h_le_hyp_12410 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have h_step_hyp_40868 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (convexMeasureDef_316 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).convex_measure_eq_lem_2594 m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [convex_measure_lt_lem_152 (J α).convex_measure_eq_lem_2594 (h_step_hyp_39358.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [h_step_hyp_40868, abs_sub_le_iff]
    constructor <;> linarith
  have h_le_hyp_2138 : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ z := by linarith
    have h_step_hyp_21172 : (0 : ℝ) < z := by linarith
    have h_eq_hyp_7932 : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos h_step_hyp_21172 3)).2 (by rw [one_mul]; exact le_self_pow₀ matrix_linear_eq_lem_13028 (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz h_step_hyp_52528 (Nat.cast_nonneg _) h_step_hyp_21172.le) hη g.val_fld_6058.le (mul_nonneg h_step_hyp_21172.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left h_eq_hyp_7932 hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have h_le_hyp_122 : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 h_le_hyp_4022.le) (inv_anti₀ (pow_pos hS0 7) val_fld_5668) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul h_le_hyp_2138 h_le_hyp_122 (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have h_le_hyp_4048 : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := h_le_hyp_6854 23 (by omega)
    have h_le_hyp_5486 : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ val_fld_5822 (by omega)
    have h_card_hyp_122 : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos val_fld_2864 r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) val_fld_2864.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * h_card_hyp_122
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_4048 val_fld_2864.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left h_le_hyp_5486 hSn
  refine ⟨sc', rfl, rfl, rfl, h_step_hyp_10188 c₀ (by omega), h_step_hyp_10188 h_step_hyp_55408 (by omega), h_mem_hyp_2728, fun X hX => ?_⟩
  have h_eq_hyp_3608 : w.zmodDef_132 N J X = w.zmodDef_132 N IsMatrixAbsExistsPred8 X := by
    simp only [CombinatoricsGraphNs232.zmodDef_132, CombinatoricsGraphNs232.IsZmodEqPred2, h_step_hyp_21432]
  have hreg := convex_measure_eq_of_zmod_lem_30 w N L F h_mem_hyp_2728 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [h_eq_hyp_3608, ← hreg]
  have h_abs_hyp_36 : ∀ IsCoreArithmeticLePred110 : σ × Fin N, dist ((IsMatrixAbsExistsPred8 IsCoreArithmeticLePred110.1).Y (X IsCoreArithmeticLePred110)) ((F IsCoreArithmeticLePred110.1).Y (X IsCoreArithmeticLePred110)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro IsCoreArithmeticLePred110
    have h_step_hyp_7792 : MatrixLinearNs1134 (X IsCoreArithmeticLePred110) := (convex_measure_iff_lem_316.mp hX).1 IsCoreArithmeticLePred110
    have h1 := convex_measure_le_of_zmod_lem_108 w (IsMatrixAbsExistsPred8 IsCoreArithmeticLePred110.1) (F IsCoreArithmeticLePred110.1) h_step_hyp_7792
    have h2 := convex_measure_le_of_measurable_abs_lem_2 (n := sc.n) (measurable_prop_lem_20 (h_step_hyp_39358.tiles IsCoreArithmeticLePred110.1))
      (measurable_prop_lem_20 (h_step_hyp_51708 IsCoreArithmeticLePred110.1)) (h_step_hyp_39358.tiles IsCoreArithmeticLePred110.1) (h_step_hyp_51708 IsCoreArithmeticLePred110.1) (J IsCoreArithmeticLePred110.1).le_one
      (h_sum_lt_hyp_6 IsCoreArithmeticLePred110.1) (hδ IsCoreArithmeticLePred110.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.zmodDef_132 N IsMatrixAbsExistsPred8 X) (w.zmodDef_132 N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [convex_measure_prop_of_sum_zmod_lem_2 w N IsMatrixAbsExistsPred8 F X hX]
    calc _ ≤ ∑ h_step_hyp_8492 : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun IsCoreArithmeticLePred110 _ => h_abs_hyp_36 IsCoreArithmeticLePred110
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h_step_hyp_6958 : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have h_step_hyp_14068 : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg h_step_hyp_14068 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left h_step_hyp_6958 (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
