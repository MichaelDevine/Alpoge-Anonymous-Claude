module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogCardZmod
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumLeLog
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem convex_measure_prop_lem_1156 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {S z : ℝ}
    (h : CoreArithmeticNs2922 c' sc g S z) : CoreArithmeticNs2922 c sc g S z := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) (h.prop_fld_696.trans h.core_arithmetic_le_lem_4808)
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact ⟨ConvexMeasureNs326.mono hcc h.exp_eventually_lem_18, h.prop_fld_696, h.core_arithmetic_le_lem_4808, le_trans (pow_le_pow_right₀ hS1 hcc) h.prop_fld_548, h.inj_le_lem_42,
    h.log_le_fld_60, h.core_arithmetic_ne_lem_180, h.exp_le_of_log_lem_10, h.prop_fld_1322, le_trans (pow_le_pow_right₀ h_le_hyp_5008 hcc) h.prop_fld_2206⟩

private theorem convex_measure_eq_lem_2102 (w : CombinatoricsGraphNs232) {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    [DecidableEq ι] {Γ : σ × ι → Type} {Z : ∀ k, towerBound → Γ k} (IsConvexMeasureExistsPred82 : CombinatoricsGraphNs454 Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (Z k) (u k)) :
    core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 (x := u) fun k => ⟨convex_measure_mem_lem_406 w.A.prod (hu k).1, (hu k).2⟩
  exact core_arithmetic_eq_lem_7622 hK u hmem

private theorem abs_eq_zero_lem_470 (A : MatrixLinearNs110) : ConvexMeasureConeNs22 {x : A.M.F | x.integrable_integral_eq_of_tendsto_lem = 0} :=
  ⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, fun c u hu => by
    show (c • u).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.integral_le_lem_12, show u.integrable_integral_eq_of_tendsto_lem = 0 from hu, mul_zero], fun u hu v core_arithmetic_eq_lem_15176 => by
    show (u ⊞₂ v).integrable_integral_eq_of_tendsto_lem = 0
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, show u.integrable_integral_eq_of_tendsto_lem = 0 from hu, show v.integrable_integral_eq_of_tendsto_lem = 0 from core_arithmetic_eq_lem_15176, add_zero]⟩

private theorem log_le_lem_1290 {T S β : ℝ} {N c₁ c₂ c : ℕ} (hT : 100 ≤ T) (hS : 100 ≤ S) (hST : S ^ c ≤ T)
    (hβ : T ^ c ≤ β) (hcc : c₁ + c₂ + 8 ≤ c) (hN1 : 1 ≤ N) (h_step_hyp_44056 : (N : ℝ) ≤ T) :
    0 < (T ^ 2)⁻¹ / 4 ∧ (T ^ 2)⁻¹ / 4 ≤ 1 ∧ 4 * N * ((T ^ 2)⁻¹ / 4) ≤ √N * (S ^ c₁)⁻¹ ∧
      2 * (N * (S ^ c₂ + 2)) ≤ 2 * N * S ^ (c₂ + 1) ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
        Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 2 * N * β * S ^ (c₂ + 1) := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_13786 : S ≤ T := le_trans (by simpa using pow_le_pow_right₀ hS1 hc1) hST
  have h_le_hyp_11272 : S ^ c₁ ≤ T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hST
  have h_lt_hyp_2048 : 0 < S ^ c₁ := pow_pos hS0 _
  have h_le_hyp_12724 : 1 ≤ S ^ c₂ := one_le_pow₀ hS1
  have h_le_hyp_9914 : S ^ c₂ + 2 ≤ S ^ (c₂ + 1) := by
    rw [pow_succ]
    nlinarith
  have val_fld_6406 : 0 < T ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · have : (T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    linarith
  · have h1 : 4 * N * ((T ^ 2)⁻¹ / 4) = N / T ^ 2 := by ring
    have h2 : (N : ℝ) / T ^ 2 ≤ T⁻¹ := by
      rw [div_le_iff₀ val_fld_6406, pow_two, ← mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', one_mul]
      exact h_step_hyp_44056
    have h3 : T⁻¹ ≤ (S ^ c₁)⁻¹ := inv_anti₀ h_lt_hyp_2048 h_le_hyp_11272
    have h4 : (S ^ c₁)⁻¹ ≤ √N * (S ^ c₁)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hN)
    rw [h1]
    linarith
  · nlinarith
  ·
    have hA : 0 < 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) := by positivity
    have hA' : 2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4) = 8 * N * (S ^ c₂ + 2) * T ^ 2 := by
      field_simp
      ring
    have hSc : S ^ (c₂ + 1) ≤ T ^ (c₂ + 1) := pow_le_pow_left₀ hS0.le h_le_hyp_13786 _
    have diff_on_diff_exists_lem_8 : Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ 8 * T ^ (c₂ + 4) := by
      have h1 := Real.log_le_sub_one_of_pos hA
      rw [hA'] at h1 ⊢
      have h2 : 8 * N * (S ^ c₂ + 2) * T ^ 2 ≤ 8 * T * T ^ (c₂ + 1) * T ^ 2 := by
        have := mul_le_mul h_step_hyp_44056 (h_le_hyp_9914.trans hSc) (by positivity) val_fld_2864.le
        nlinarith [pow_pos val_fld_2864 2]
      have h3 : 8 * T * T ^ (c₂ + 1) * T ^ 2 = 8 * T ^ (c₂ + 4) := by ring
      linarith
    have deriv_coeff_nat_deg_le_lem_6 : 16000 * T ^ (c₂ + 5) ≤ T ^ c := by
      have h1 : T ^ (c₂ + 8) ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
      have h2 : T ^ (c₂ + 8) = T ^ (c₂ + 5) * T ^ 3 := by ring
      have h3 : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢
        linarith
      have h4 : 0 < T ^ (c₂ + 5) := by positivity
      nlinarith
    have h_eq_hyp_322 : 2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤ β := by
      have h5 : 2000 * (N : ℝ) * (8 * T ^ (c₂ + 4)) ≤ 16000 * T ^ (c₂ + 5) := by
        have : T ^ (c₂ + 5) = T * T ^ (c₂ + 4) := by ring
        rw [this]
        nlinarith [pow_pos val_fld_2864 (c₂ + 4)]
      have core_arithmetic_eq_lem_23628 : 2000 * (N : ℝ) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
          2000 * N * (8 * T ^ (c₂ + 4)) := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)
      linarith
    have h_ne_zero_hyp_1696 : 0 ≤ β := le_trans (by positivity) hβ
    have e1 : N * (β * S ^ c₂) ≤ N * β * S ^ (c₂ + 1) := by
      have : S ^ c₂ ≤ S ^ (c₂ + 1) := pow_le_pow_right₀ hS1 (by omega)
      have := mul_le_mul_of_nonneg_left this (mul_nonneg val_fld_4070.le h_ne_zero_hyp_1696)
      nlinarith
    have e2 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) ≤
        N * β * S ^ (c₂ + 1) := by
      have h7 : N * 2000 * (N * (S ^ c₂ + 2)) * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)) =
          (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) := by ring
      rw [h7]
      have h_dvd_hyp_98 : (N : ℝ) * (S ^ c₂ + 2) ≤ N * S ^ (c₂ + 1) := mul_le_mul_of_nonneg_left h_le_hyp_9914 val_fld_4070.le
      calc (N * (S ^ c₂ + 2)) * (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4)))
          ≤ (N * S ^ (c₂ + 1)) * β := by
            rcases le_or_gt 0 (2000 * N * Real.log (2 * (N * (S ^ c₂ + 2)) / ((T ^ 2)⁻¹ / 4))) with h | h
            · exact mul_le_mul h_dvd_hyp_98 h_eq_hyp_322 h (by positivity)
            · nlinarith [mul_pos val_fld_4070 (by positivity : (0:ℝ) < S ^ c₂ + 2)]
        _ = N * β * S ^ (c₂ + 1) := by ring
    linarith

theorem zmod_eq_of_log_card_lem (hH : IsExpGaloisExistsPred) : ∀ c₁ : ℕ, ∃ c₂ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ),
    CoreArithmeticNs2922 c sc g S z → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ S →
    ∀ (a : σ → ℕ → ℝ → ℝ≥0), (∀ α, g.CoreArithmeticNs2604 (a α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ sc.T →
    ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
      w.ConvexMeasureNs14 (w.zmodDef_132 N J X) (2 * N * S ^ c₂) (2 * N * g.β * S ^ c₂) (2 * Real.sqrt N * (S ^ c₁)⁻¹) := by
  intro c₁
  obtain ⟨c₂, c₀, hC⟩ := ArtinDedekindLSeries.log_card_zmod_le_lem hH c₁
  refine ⟨c₂ + 1, max c₀ (c₁ + c₂ + 8), ?_⟩
  intro w sc g S z hM σ _ _ hσ a ha q _ hq hqz J N hN1 h_step_hyp_44056 X hX
  have hc0 : c₀ ≤ max c₀ (c₁ + c₂ + 8) := le_max_left _ _
  have hcc : c₁ + c₂ + 8 ≤ max c₀ (c₁ + c₂ + 8) := le_max_right _ _
  have prop_fld_1538 : CoreArithmeticNs2922 c₀ sc g S z := convex_measure_prop_lem_1156 hc0 hM
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hM.prop_fld_696.trans hM.core_arithmetic_le_lem_4808
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_step_hyp_61750 : sc.T ^ max c₀ (c₁ + c₂ + 8) ≤ g.β := hM.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_61750
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have polynomial_rings_eq_lem_1442 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := by
    intro α
    have deriv_coeff_nat_deg_le_lem_6 : (g.β * sc.T) ^ c₀ ≤ (g.β * sc.T) ^ max c₀ (c₁ + c₂ + 8) := pow_le_pow_right₀ h_le_hyp_5008 hc0
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hY) (hq α)
    · have h0 : sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by positivity)
      exact le_trans h0 (Nat.cast_nonneg _)
  let IsAbelianHeightsLtPred32 : (towerBound → ∀ α : σ, ZMod (q α)) → w.A.M.F := fun E => w.IsZmodEqPred2 J fun α ω => E ω α
  have h_coeff_hyp_82 : Eqv IsAbelianHeightsLtPred32 := by
    intro g' E hE
    show g' • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [abs_eq_lem_178]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) (convex_measure_prop_of_zmod_lem_206 (X := fun α ω => E ω α) hE α)]
    rfl
  have h_ne_zero_hyp_1232 : ∀ E, MatrixLinearNs1134 E → (IsAbelianHeightsLtPred32 E).integrable_integral_eq_of_tendsto_lem = 0 := fun E hE =>
    (abs_eq_zero_lem_470 w.A).core_arithmetic_prop_lem_1546 fun α _ => (J α).mean _ (convex_measure_prop_of_zmod_lem_206 (X := fun α ω => E ω α) hE α)
  have hy₀ : ∀ E, MatrixLinearNs1134 E → ∃ y₀, IsRat w.d y₀ (S ^ c₂) (g.β * S ^ c₂) ∧ dist y₀ (IsAbelianHeightsLtPred32 E) ≤ (S ^ c₁)⁻¹ :=
    fun E hE => hC w sc g S z prop_fld_1538 σ hσ a ha q polynomial_rings_eq_lem_1442 hqz J (fun α ω => E ω α) hE
  have h_det_hyp_82 : ∀ k, MatrixLinearNs1134 (X k) := (convex_measure_iff_lem_316.mp hX).1
  have hXI : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp hX).2
  let matrix_linear_subset_lem_6 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → ∀ α : σ, ZMod (q α)) :=
    { toFun := fun F i α => F (α, i), invFun := fun G k => G k.2 k.1,
      left_inv := fun F => rfl, right_inv := fun G => rfl }
  let CombinatoricsGraphNs270 : Fin N → towerBound → ∀ α : σ, ZMod (q α) := fun i ω α => X (α, i) ω
  have hXs : MatrixLinearNs1134 fun ω i => CombinatoricsGraphNs270 i ω := hX.comp (convex_measure_eq_lem_4216 matrix_linear_subset_lem_6)
  have h_step_hyp_11036 : ∀ i, MatrixLinearNs1134 (CombinatoricsGraphNs270 i) := (convex_measure_iff_lem_316.mp hXs).1
  obtain ⟨matrixLinearDef_1292, I, hId, h_lin_indep_not_hyp⟩ := CombinatoricsGraphNs454.disjoint_exists_lem_48 (convex_measure_iff_lem_316.mp hXs).2
  let h_step_hyp_30068 : Fin N → towerBound → ∀ α : σ, ZMod (q α) := fun i => convex_measure_eq_lem_1760 matrixLinearDef_1292 (CombinatoricsGraphNs270 i)
  let h_step_hyp_18274 : Fin N → towerBound → Unit := fun _ _ => ()
  let artin_galois_eq_of_mvpoly_poly_lem_324 : (Fin N → ∀ α : σ, ZMod (q α)) ≃ (Fin N → (∀ α : σ, ZMod (q α)) × Unit) :=
    { toFun := fun G i => (G i, ()), invFun := fun G i => (G i).1,
      left_inv := fun G => rfl, right_inv := fun G => rfl }
  have h_step_hyp_16302 : MatrixLinearNs1134 fun ω i => h_step_hyp_30068 i ω := hXs.convex_measure_eq_lem_1760 matrixLinearDef_1292
  have hU : MatrixLinearNs1134 fun ω i => (h_step_hyp_30068 i ω, h_step_hyp_18274 i ω) := h_step_hyp_16302.comp (convex_measure_eq_lem_4216 artin_galois_eq_of_mvpoly_poly_lem_324)
  have hIn : ∀ i, DependsOn (mvpoly_poly_eq_lem_28 (h_step_hyp_30068 i) (h_step_hyp_18274 i)) (I i : Set CombinatoricsGraphNs16) := fun i ω ω' h =>
    Prod.ext (h_lin_indep_not_hyp i h) rfl
  obtain ⟨y, hyR, -, h_step_hyp_37684, -⟩ := combinatorics_graph_prop_lem_966 w IsAbelianHeightsLtPred32 h_coeff_hyp_82 h_ne_zero_hyp_1232 hy₀ hN1 h_step_hyp_30068 h_step_hyp_18274 hU I hIn hId
  have h_eq_hyp_3608 : w.zmodDef_132 N J X = core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) :=
    convex_measure_eq_lem_2102 w hXI (fun k => (J k.1).Y (X k))
      (fun k => ⟨(J k.1).mean _ (h_det_hyp_82 k), (J k.1).fix _ (h_det_hyp_82 k)⟩)
  have hg : (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (h_step_hyp_30068 i)) = matrixLinearDef_1292 • core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i) := by
    rw [abs_eq_lem_178]
    congr 1
    funext i
    exact (h_coeff_hyp_82 matrixLinearDef_1292 (CombinatoricsGraphNs270 i) (h_step_hyp_11036 i)).symm
  have hST : S ^ max c₀ (c₁ + c₂ + 8) ≤ sc.T := hM.prop_fld_548
  obtain ⟨prop_fld_1244, hδ1, hdist, hrange, h_le_hyp_3772⟩ :=
    log_le_lem_1290 (N := N) (c₁ := c₁) (c₂ := c₂) h_le_hyp_13692 h_le_hyp_1344 hST h_step_hyp_61750 hcc hN1 h_step_hyp_44056
  have hR1 : (1 : ℝ) ≤ S ^ c₂ := one_le_pow₀ hS1
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_6104, -⟩ := sum_le_of_log_card_lem w (Finset.univ : Finset (Fin N)) (N := N) (by simp) y
    (fun i _ => (hyR i).mean) (fun _ => g.β * S ^ c₂) (fun _ => 0)
    (fun i _ => ⟨y i, hyR i, by simp⟩) prop_fld_1244 hδ1 hR1 rfl rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, zero_add] at core_arithmetic_eq_lem_15176 h_eq_hyp_6104
  refine ⟨matrixLinearDef_1292⁻¹ • v, (IsRat.g w.witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_eq_lem_15176 matrixLinearDef_1292⁻¹).mono hrange h_le_hyp_3772, ?_⟩
  rw [h_eq_hyp_3608]
  calc dist (matrixLinearDef_1292⁻¹ • v) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i))
      = dist v (matrixLinearDef_1292 • core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (CombinatoricsGraphNs270 i)) := by
        rw [← dist_smul matrixLinearDef_1292, smul_inv_smul]
    _ = dist v (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (h_step_hyp_30068 i)) := by rw [hg]
    _ ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ y) + dist (core_arithmetic_prop_lem_1546 Finset.univ y) (core_arithmetic_prop_lem_1546 Finset.univ fun i => IsAbelianHeightsLtPred32 (h_step_hyp_30068 i)) :=
        dist_triangle _ _ _
    _ ≤ √N * (S ^ c₁)⁻¹ + √N * (S ^ c₁)⁻¹ := add_le_add (h_eq_hyp_6104.trans hdist) h_step_hyp_37684
    _ = 2 * √N * (S ^ c₁)⁻¹ := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
