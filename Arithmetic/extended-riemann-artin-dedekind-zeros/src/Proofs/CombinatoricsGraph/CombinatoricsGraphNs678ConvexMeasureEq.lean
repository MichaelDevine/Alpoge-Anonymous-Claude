module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CombinatoricsGraphNs678MatrixLinearNs104
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred36
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs194ConvexMeasure146
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs678CombinatoricsGraph1336
public import Proofs.CoreArithmetic.CoreArithmeticNs446CoreArithmeticLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1044ConvexMeasure788
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs298ZmodStruct24

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

private theorem convex_measure_eq_lem_4564 {w : CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {ξ ζ : ConvexMeasureNs1988 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem zmod_eq_of_bij_lem_22 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => IsZmodZmodEqPred20 a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [IsZmodZmodEqPred20] at this
    exact add_right_cancel this
  · funext α
    simp only [IsZmodZmodEqPred20, sub_add_cancel]

private abbrev combinatoricsGraphDef_586 {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, IsZmodZmodEqPred20 d.2 c)

private theorem combinatorics_graph_eq_of_bij_lem_12 {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => combinatoricsGraphDef_586 d c := by
  have hb := zmod_eq_of_bij_lem_22 (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [combinatoricsGraphDef_586, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem combinatorics_graph_eq_of_bij_lem_2 {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => coreArithmeticDef_1552 p c := by
  have hb := zmod_eq_of_bij_lem_22 (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [coreArithmeticDef_1552, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem combinatorics_graph_le_lem_2116 {T τ S : ℝ} (hT : 2 ≤ T) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : AnalyticZeroFree.artinGaloisDef_72 τ S ≤ (T ^ 2)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  unfold AnalyticZeroFree.artinGaloisDef_72
  have complex_analytic_lt_lem_12 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have core_arithmetic_eq_lem_18972 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← core_arithmetic_eq_lem_18972]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have h_mem_hyp_1942 : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_lt_hyp_562 : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have core_arithmetic_eq_lem_18972 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have witt_subspace_eq_lem_2668 : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [core_arithmetic_eq_lem_18972] at complex_analytic_lt_lem_12
  rw [witt_subspace_eq_lem_2668] at h_mem_hyp_1942
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem combinatorics_graph_le_lem_204 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {h_step_hyp_51048 τ : ℝ}
    (hΛ : h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ)) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (h_step_hyp_51048 * AnalyticZeroFree.artinGaloisDef_72 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + ConvexMeasureNs1482.tendstoDef sc 3) +
        (h_step_hyp_51048 + 20) * AnalyticZeroFree.artinGaloisDef_72 τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 1) * s ≤
      ConvexMeasureNs1482.tendstoDef sc 9 * s := by
  have h_le_hyp_11280 : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_le_hyp_10122 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_val_hyp_138 : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := h_val_hyp_138 (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_lt_hyp_160 := combinatorics_graph_le_lem_2116 (by linarith) (by positivity) le_rfl hS hS0
  have h_step_hyp_41374 := combinatorics_graph_le_lem_2116 (by linarith) h_le_hyp_8702 hτ hS hS0
  have h_le_hyp_9626 : h_step_hyp_51048 ≤ sc.T := le_trans hΛ (h_val_hyp_138 (by norm_num))
  have h_sqrt_le_hyp_58 : (0 : ℝ) ≤ AnalyticZeroFree.artinGaloisDef_72 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_sqrt_le_hyp_18 : (0 : ℝ) ≤ AnalyticZeroFree.artinGaloisDef_72 τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have h_step_hyp_5654 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : h_step_hyp_51048 * AnalyticZeroFree.artinGaloisDef_72 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← h_step_hyp_5654]; exact mul_le_mul h_le_hyp_9626 h_lt_hyp_160 h_sqrt_le_hyp_58 val_fld_2864.le
  have hB : (h_step_hyp_51048 + 20) * AnalyticZeroFree.artinGaloisDef_72 τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← h_step_hyp_5654, ← mul_assoc]; exact mul_le_mul (by linarith) h_step_hyp_41374 h_sqrt_le_hyp_18 (by linarith)
  have h_sum_hyp_8 : ∀ k : ℕ, ConvexMeasureNs1482.tendstoDef sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have h_lt_hyp_2108 : ∀ k : ℕ, k ≤ 4 → ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc 4 := fun k hk => by
    rw [h_sum_hyp_8, h_sum_hyp_8]
    apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h_step_hyp_45116 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    rw [h_sum_hyp_8, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_13094 : 11 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans h_le_hyp_10122 (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
    rw [h_sum_hyp_8, h_sum_hyp_8]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add val_fld_2864]; ring_nf
  have he1 := h_lt_hyp_2108 1 (by norm_num)
  have h_eq_hyp_1590 := h_lt_hyp_2108 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by rw [h_sum_hyp_8]; positivity
  have h_le_hyp_7418 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by rw [h_sum_hyp_8]; positivity
  have h_lt_hyp_388 : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg h_lt_hyp_388 h_le_hyp_7418) h_lt_hyp_388)]

private theorem combinatorics_graph_le_lem_2316 {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {M : ℕ} (hS : ConvexMeasureNs1532.LogStruct46 ce c B x sc h) (hst : LogStruct c Θ sc h η M) :
    ConvexMeasureNs1482.IsTendstoEqPred20 sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 hc) hst.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by norm_num)) deriv_coeff_nat_deg_le_lem_6
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans h_le_hyp_10286 prop_fld_1586
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_eq_hyp_322 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) deriv_coeff_nat_deg_le_lem_6
  refine ⟨⟨?_, le_trans hst.coreArithmeticDef_1150 h_eq_hyp_322, ?_⟩, h_eq_hyp_322, ?_, val_fld_5822⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 _
      _ ≤ sc.T := deriv_coeff_nat_deg_le_lem_6
  · rw [hS.polynomial_rings_iff_lem_178, Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right prop_fld_1586 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem core_arithmetic_eq_lem_10226 (hH : IsExpGaloisExistsPred) : ∃ (h_step_hyp_17068 : ℕ) (C : ℝ), ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → AbelianHeightsNs136)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ),
    MatrixLinearNs104 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em →
    ∀ Y : CoreArithmeticStruct356 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em,
    ∀ ζ : ∀ α, ZmodLogZmodStruct w sc q₃ ((b α).convex_measure_eq_lem_2594 h η), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      Le coreArithmeticDef_1552 (ConvexMeasureNs1482.IsZmodZmodPropPred24 (1 / 2) (fun _ : σ => q₂) Y.y) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
        ((C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_step_hyp_33594, matrix_eq_zero_lem_168⟩ := CoreArithmeticNs446.core_arithmetic_le_lem_410 hH
  obtain ⟨h_step_hyp_28548, hM⟩ := combinatorics_graph_prop_lem_1336 hH
  refine ⟨max (max h_step_hyp_33594 h_step_hyp_28548) 20, 3, fun ce hce => ?_⟩
  obtain ⟨linearRecurrenceDef_38, h_step_hyp_17692⟩ := matrix_eq_zero_lem_168 ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨matrixDef_390, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max linearRecurrenceDef_38 matrixDef_390) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y ζ hζ
  obtain ⟨hT, prop_fld_1586, h_le_hyp_4558, val_fld_5822⟩ :=
    combinatorics_graph_le_lem_2316 (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.prime_val_lt_lem_2 H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names prop_fld_1586
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_hyp_2010) h'
  have h_step_hyp_35324 : (q₃ : ℝ) ≤ q₁' := hle H.val_fld_96
  have h_le_hyp_5842 : (q₁' : ℝ) ≤ q₁ := hle H.val_fld_496
  have h_le_hyp_2766 : (q₁ : ℝ) ≤ q := hle H.val_fld_4388
  have diff_on_diff_exists_lem_8 : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.log_le_fld_12 prop_fld_1586)
  have CombinatoricsGraphNs80 := h_step_hyp_17692 c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H
  have J₁ : ∀ α, w.ConvexMeasureNs1206 sc q₁ ((b α).convex_measure_eq_lem_2594 h η) := fun α =>
    (CombinatoricsGraphNs80 α q₁ (le_trans h_step_hyp_35324 h_le_hyp_5842) h_le_hyp_2766).some
  have J₁' : ∀ α, w.ConvexMeasureNs1206 sc q₁' ((b α).convex_measure_eq_lem_2594 h η) := fun α =>
    (CombinatoricsGraphNs80 α q₁' h_step_hyp_35324 (le_trans h_le_hyp_5842 h_le_hyp_2766)).some
  have J₀ : ∀ α, w.ConvexMeasureNs1206 sc q ((b α).convex_measure_eq_lem_2594 h η) := fun α =>
    (CombinatoricsGraphNs80 α q (le_trans h_step_hyp_35324 (le_trans h_le_hyp_5842 h_le_hyp_2766)) le_rfl).some
  choose ζ₁ h_step_hyp_60988 hζ₁ using fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT (diff_on_diff_exists_lem_8 q₁ h_le_hyp_2766) (J₁ α)
  choose h_step_hyp_50276 h_step_hyp_58428 h_step_hyp_4062 using fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT (diff_on_diff_exists_lem_8 q₁' (le_trans h_le_hyp_5842 h_le_hyp_2766)) (J₁' α)
  have h1 := ConvexMeasureNs1482.convex_measure_prop_of_card_zmod_lem_42 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.val_fld_4388)
    (fun _ => H.val_fld_706) (fun _ => H.val_fld_496)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (Nat.cast_nonneg _)) H.val_fld_496
  have h2 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h1 (CombinatoricsGraphNs1044.combinatorics_graph_prop_of_log_card_lem_4 (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ h_step_hyp_50276 hζ₁ h_step_hyp_4062 (fun _ => hq4) (fun _ => H.val_fld_4388)
    (fun _ => diff_on_diff_exists_lem_8 q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (ConvexMeasureNs1482.zmodZmodDef_162 q₁' q₃) (h_step_hyp_50276 α).toConvexMeasureNs1988 (ζ α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 1) := fun α => by
    rw [h_step_hyp_58428 α]
    exact ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.val_fld_496 (diff_on_diff_exists_lem_8 q₁ h_le_hyp_2766) (J₁ α) (hζ α)
      H.val_fld_96 (diff_on_diff_exists_lem_8 q₁' (le_trans h_le_hyp_5842 h_le_hyp_2766)) hT
  have hpi : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50276 α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
      (Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 1 ^ 2)) := PolynomialRingsNs52.sqrt_sum_eq_lem hfc
  have abs_eq_lem_1044 := ConvexMeasureNs194.convex_measure_prop_of_bij_lem_8 (PolynomialRingsNs52.convex_measure_eq_lem_1682 hpi (1 / 2))
    (matrix_linear_eq_lem_9380 (Φ := Box fun _ : σ => q₁)) (act' := combinatoricsGraphDef_586) combinatorics_graph_eq_of_bij_lem_12 (fun _ _ => rfl)
  have hpz := ConvexMeasureNs194.convex_measure_prop_of_bij_lem_2 (w := w) (act := (combinatoricsGraphDef_586 : _ → (Box fun _ : σ => q₃) → _)) combinatorics_graph_eq_of_bij_lem_12
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have matrix_linear_le_lem_250 := PolynomialRingsNs52.core_arithmetic_le_lem_86 hpz abs_eq_lem_1044
  have prod_prop_lem : ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_2316 (1 / 2)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50276 α).toConvexMeasureNs1988)) =
      PolynomialRingsNs52.add (convex_measure_prop_lem_130 (1 / 2) Prod.fst (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_50276 α).toConvexMeasureNs1988))) := by
    apply convex_measure_eq_lem_4564
    funext Z
    simp [ConvexMeasureNs1988.box, ConvexMeasureNs1988.convexMeasureDef_108, PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, ConvexMeasureNs1988.coreArithmeticDef_2316, ConvexMeasureNs1988.smul]
  have witt_subspace_eq_zero_lem_174 : PolynomialRingsNs52.add (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (Box fun _ : σ => q₃)) (ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) =
      ConvexMeasureNs1988.smul (1 / 2) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) := by
    apply convex_measure_eq_lem_4564
    funext X
    simp [PolynomialRingsNs52.add, ConvexMeasureNs1988.convexMeasureDef_800, mvpoly_poly_eq_lem_20]
  rw [witt_subspace_eq_zero_lem_174, ← prod_prop_lem] at matrix_linear_le_lem_250
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em H Y
  have h_lt_hyp_2166 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have h_lt_hyp_1886 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have h_le_hyp_8702 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have h_card_le_hyp_44 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ h_lt_hyp_2166]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.val_fld_96 (inv_nonneg.mpr h_lt_hyp_1886.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := h_le_hyp_4558
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans h_card_le_hyp_44 (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822))
  have hW := CombinatoricsGraphNs298.card_zmod_ne_lem_2 (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast h_step_hyp_35324)
  have h3 := PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (act := ConvexMeasureNs1482.IsZmodZmodPropPred36) (combinatoricsGraphDef_586 := combinatoricsGraphDef_586) (h_step_hyp_41292 := coreArithmeticDef_1552) h2 matrix_linear_le_lem_250 combinatorics_graph_eq_of_bij_lem_2 h_le_hyp_8702 hτ1
    (by convert hW) hMod
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have h_step_hyp_51018 : (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 1 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq h_step_hyp_51018,
      mul_comm]
  have htail := combinatorics_graph_le_lem_204 hT H.prop_fld_574 h_le_hyp_8702 h_card_le_hyp_44 hs1
  rw [hsq]
  rw [H.val_fld_872]
  have hem := mul_le_mul_of_nonneg_left hs1 H.prop_fld_1982
  have hd := mul_nonneg H.prop_fld_2366 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678
