module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart50
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe482
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AnalyticZeroFree.ConvexMeasureNs272
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def core_arithmetic_eq_lem_258 (g : CoreArithmeticNs2422) (L m : ℕ) (x : ℝ) : ℤ := ⌊Real.log (x / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋

def IsConvexMeasureEqZeroPred6 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) : ℝ → ℝ :=
  IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) ((m : ℝ) ^ 40)⁻¹
    (g.convexMeasureDef_266 L / 2) (core_arithmetic_eq_lem_258 g L m (m * wd)) (core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd))

theorem convex_measure_eq_zero_lem_356 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) {μ : ℝ} (hμ : μ ≤ 0) :
    IsConvexMeasureEqZeroPred6 g L m ℓ wd μ = 0 := by
  simp [IsConvexMeasureEqZeroPred6, IsLogLtPred2, not_lt.mpr hμ]

theorem convex_measure_prop_of_prime_lem_46 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.ConvexMeasureNs74 ω S n a q B e) : w.ConvexMeasureNs74 ω S n a q' B e := by
  subst hq
  exact h

theorem convex_measure_eq_lem_2334 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E)
    (e : Γ ≃ Δ) : MatrixLinearNs1134 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem convex_measure_eq_of_prime_lem_18 {w : CombinatoricsGraphNs232} {ω : ConvexMeasureNs10} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (h_step_hyp_6698 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : ConvexMeasureShapesNs ω S n s) {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.ConvexMeasureNs74 ω S n s (fun p => q (h_step_hyp_6698.symm p)) B e) :
    w.ConvexMeasureNs74 ω S n (fun P x => s P (h_step_hyp_6698 x)) q B e := by
  intro X hX
  have hX' : MatrixLinearNs1134 (fun o (p : Fin A × Fin A) => X (h_step_hyp_6698.symm p) o) :=
    convex_measure_eq_lem_2334 hX (Equiv.piCongrLeft' (fun x => ZMod (q x)) h_step_hyp_6698)
  have h2 := (h (fun p => X (h_step_hyp_6698.symm p)) hX').tensor_liouville_eq_of_matrix_lem hst h_step_hyp_6698.symm
  have hV : ((fun p => core_arithmetic_iff_lem_206 (X (h_step_hyp_6698.symm p))) ∘ h_step_hyp_6698.symm.symm) = fun x => core_arithmetic_iff_lem_206 (X x) := by
    funext x
    have key : ∀ y, y = x → core_arithmetic_iff_lem_206 (X y) = core_arithmetic_iff_lem_206 (X x) := by rintro y rfl; rfl
    exact key _ (h_step_hyp_6698.symm_apply_apply x)
  have ha : (fun P => s P ∘ h_step_hyp_6698.symm.symm) = fun P x => s P (h_step_hyp_6698 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem exp_le_lem_550 {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    0 ≤ core_arithmetic_eq_lem_258 g L m (m * wd) ∧ core_arithmetic_eq_lem_258 g L m (m * wd) ≤ core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) ∧
      g.convexMeasureDef_266 L / 2 * Real.exp (((core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
        coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  have prop_fld_236 : 0 < g.convexMeasureDef_266 L := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
    exact mul_pos g.val_fld_5168 (Real.exp_pos _)
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hh₀ : 0 < ((m : ℝ) ^ 40)⁻¹ := inv_pos.mpr (by positivity)
  have hh₁ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm
  have h_deriv_hyp_20 : g.convexMeasureDef_266 L ≤ wd := by
    have := hR.prop_fld_1486
    nlinarith
  have h_eq_hyp_7906 : 0 < wd := lt_of_lt_of_le prop_fld_236 h_deriv_hyp_20
  have h_eq_hyp_8578 : wd ≤ (m : ℝ) * wd := le_mul_of_one_le_left h_eq_hyp_7906.le hm
  have h_lt_hyp_1186 : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this h_eq_hyp_7906.le
  have hM2 : g.convexMeasureDef_266 L / 2 ≤ (m : ℝ) * wd := by linarith
  have hj2 : 0 < g.convexMeasureDef_266 L / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold core_arithmetic_eq_lem_258
    refine Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ?_) hh₀.le)
    rw [le_div_iff₀ hj2]
    linarith
  · unfold core_arithmetic_eq_lem_258
    refine Int.floor_le_floor (div_le_div_of_nonneg_right ?_ hh₀.le)
    refine Real.log_le_log (div_pos (by linarith) hj2) ?_
    exact div_le_div_of_nonneg_right h_lt_hyp_1186 hj2.le
  · set x := Real.log ((m : ℝ) ^ 2 * wd / (g.convexMeasureDef_266 L / 2)) with hx
    have ha0 : 0 < (m : ℝ) ^ 2 * wd / (g.convexMeasureDef_266 L / 2) := div_pos (by linarith) hj2
    have hfl : ((core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) ≤ x / ((m : ℝ) ^ 40)⁻¹ := by
      unfold core_arithmetic_eq_lem_258
      exact Int.floor_le _
    have hρ : ((coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) < 1 / 20 / ((m : ℝ) ^ 40)⁻¹ + 1 := by
      unfold coreArithmeticDef_400
      exact Nat.ceil_lt_add_one (div_nonneg (by norm_num) hh₀.le)
    have hsum : (((core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) +
        coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹ ≤ x + 1 := by
      have h1 : ((core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) : ℤ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤ x := by
        have := mul_le_mul_of_nonneg_right hfl hh₀.le
        rwa [div_mul_cancel₀ _ hh₀.ne'] at this
      have h2 : ((coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℝ) * ((m : ℝ) ^ 40)⁻¹ ≤
          1 / 20 + ((m : ℝ) ^ 40)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hρ.le hh₀.le
        rwa [add_mul, div_mul_cancel₀ _ hh₀.ne', one_mul] at this
      have hh₂ : ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 2 := by
        have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have : (2 : ℝ) ≤ (m : ℝ) ^ 40 := le_trans matrix_linear_eq_zero_lem_508 (le_self_pow₀ hm (by norm_num))
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
      rw [add_mul]
      linarith
    have matrix_linear_eq_lem_5150 : Real.exp (x + 1) = (m : ℝ) ^ 2 * wd / (g.convexMeasureDef_266 L / 2) * Real.exp 1 := by
      rw [Real.exp_add, hx, Real.exp_log ha0]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc g.convexMeasureDef_266 L / 2 * Real.exp (((core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) : ℝ) +
          coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹)
        ≤ g.convexMeasureDef_266 L / 2 * Real.exp (x + 1) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hj2.le
      _ = (m : ℝ) ^ 2 * wd * Real.exp 1 := by rw [matrix_linear_eq_lem_5150]; field_simp
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith

theorem measurable_prop_lem_34 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) :
    Measurable (IsConvexMeasureEqZeroPred6 g L m ℓ wd) :=
  ConvexMeasureNs1386.measurable_prop_lem_50 _ _ _ _ _ _

theorem convex_measure_eq_zero_lem_234 (A α : ℕ) (x : ℝ) : 0 ≤ absDef_2 A α x ∧ absDef_2 A α x ≤ 1 := by
  unfold absDef_2
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem convex_measure_eq_zero_lem_556 (A α : ℕ) : absDef_2 A α 0 = 0 := by
  unfold absDef_2
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem cont_le_lem_10 (A α : ℕ) : Continuous (absDef_2 A α) := by
  unfold absDef_2
  fun_prop

theorem convex_measure_le_lem_3038 (g : CoreArithmeticNs2422) (L m : ℕ) {ℓ : ℝ} (hℓ : 1 ≤ 200 * ℓ) (wd μ : ℝ) :
    0 ≤ IsConvexMeasureEqZeroPred6 g L m ℓ wd μ := by
  have he := convex_measure_eq_lem_1098 (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  unfold IsConvexMeasureEqZeroPred6 IsLogLtPred2
  split_ifs
  · exact ConvexMeasureNs1386.core_arithmetic_eq_zero_lem_770 he (by norm_num) _ _ _
  · exact le_rfl

theorem convex_measure_eq_lem_396 (g : CoreArithmeticNs2422) (L m h : ℕ) (ℓ wd : ℝ) (α : ℕ) :
    ConvexMeasureNs1910 1 (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (IsConvexMeasureEqZeroPred6 g L m ℓ wd μ)).toNNReal) := by
  refine convex_measure_prop_of_measurable_lem_30 ?_ ⟨1, fun μ => ?_⟩
  · exact ((cont_le_lem_10 _ _).measurable.comp (measurable_prop_lem_34 g L m ℓ wd)).real_toNNReal
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (convex_measure_eq_zero_lem_234 _ _ _).1]
    exact (convex_measure_eq_zero_lem_234 _ _ _).2

theorem convex_measure_le_lem_2050 (g : CoreArithmeticNs2422) (L m h : ℕ) (ℓ wd : ℝ) (α i : ℕ) (μ : ℝ) :
    ((convexMeasureDef_644 (fun μ => (absDef_2 (2 ^ h) α (IsConvexMeasureEqZeroPred6 g L m ℓ wd μ)).toNNReal) i μ : ℝ≥0) : ℝ) ≤ 1 := by
  unfold convexMeasureDef_644
  split_ifs
  · rw [Real.coe_toNNReal _ (convex_measure_eq_zero_lem_234 _ _ _).1]
    exact (convex_measure_eq_zero_lem_234 _ _ _).2
  · simp

theorem convex_measure_ne_zero_lem_62 (g : CoreArithmeticNs2422) (L m : ℕ) {ℓ : ℝ} (wd : ℝ) (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ μ, IsConvexMeasureEqZeroPred6 g L m ℓ wd μ ≠ 0 → μ ∈ Set.Icc lo hi := by
  have he := convex_measure_eq_lem_1098 (η := 1 / 20) (L := 200 * ℓ) (by norm_num) (by norm_num) hℓ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; positivity
  obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = g.convexMeasureDef_266 L / 2 := ⟨_, rfl⟩
  have hβ : 0 < β' := by
    rw [hβ']; unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32; have := g.val_fld_5168; positivity
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : ℤ, j₁ = core_arithmetic_eq_lem_258 g L m (m * wd) := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ j₂ : ℤ, j₂ = core_arithmetic_eq_lem_258 g L m ((m : ℝ) ^ 2 * wd) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ := ⟨_, rfl⟩
  refine ⟨β' * Real.exp (((j₁ : ℝ) - ρ) * h₀), β' * Real.exp (((j₂ : ℝ) + ρ) * h₀),
    by positivity, fun μ hμ => ?_⟩
  unfold IsConvexMeasureEqZeroPred6 IsLogLtPred2 at hμ
  rw [← hh₀, ← hβ', ← hj₁, ← hj₂] at hμ
  split_ifs at hμ with hpos
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (μ / β') / h₀ := ⟨_, rfl⟩
    rw [← hx] at hμ
    have ht : ¬ (⌊x⌋ < j₁ - ρ ∨ j₂ + ρ ≤ ⌊x⌋) := fun hc =>
      hμ (ConvexMeasureNs1386.core_arithmetic_eq_zero_lem_734 he (by norm_num) (by norm_num) hh (by rw [hh₀, ← hρ]; exact hc))
    push Not at ht
    obtain ⟨h1, h2⟩ := ht
    have hx1 : (j₁ : ℝ) - ρ ≤ x := by
      have := Int.floor_le x
      have h_eq_hyp_8490 : ((j₁ - ρ : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast h1
      push_cast at h_eq_hyp_8490
      linarith
    have hx2 : x ≤ (j₂ : ℝ) + ρ := by
      have := Int.lt_floor_add_one x
      have h2' : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ ((j₂ + ρ : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h2
      push_cast at h2'
      linarith
    have hμβ : μ = β' * Real.exp (x * h₀) := by
      have diff_on_diff_exists_lem_8 : x * h₀ = Real.log (μ / β') := by rw [hx]; field_simp
      rw [diff_on_diff_exists_lem_8, Real.exp_log (div_pos hpos hβ)]
      field_simp
    rw [hμβ]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx1 hh.le)) hβ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx2 hh.le)) hβ.le⟩
  · exact absurd rfl hμ

theorem measurable_le_lem_28 (g : CoreArithmeticNs2422) (i₀ i₁ i : ℕ) : Measurable (g.sumDef_520 i₀ i₁ i) := by
  unfold CoreArithmeticNs2422.sumDef_520
  split_ifs
  · exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc)
  · exact measurable_const

theorem convex_measure_le_lem_1078 (g : CoreArithmeticNs2422) (i₀ i₁ i : ℕ) (μ : ℝ) : ((g.sumDef_520 i₀ i₁ i μ : ℝ≥0) : ℝ) ≤ i₁ := by
  unfold CoreArithmeticNs2422.sumDef_520
  split_ifs
  · have hle : ∀ j ∈ Finset.Ico i₀ i₁, (g.absDef_114 j).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun j _ => by
      unfold Set.indicator
      split_ifs <;> simp
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    have h2 : ((((Finset.Ico i₀ i₁).card • (1 : ℝ≥0)) : ℝ≥0) : ℝ) ≤ i₁ := by
      simp only [Nat.card_Ico, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le _ _
    exact (NNReal.coe_le_coe.mpr h1).trans h2
  · simp

theorem exp_eq_zero_lem_14 (g : CoreArithmeticNs2422) (i₀ i₁ i : ℕ) (μ : ℝ) (h : g.sumDef_520 i₀ i₁ i μ ≠ 0) :
    i = 0 ∧ μ ∈ Set.Icc g.β (g.β * Real.exp (i₁ * g.η)) := by
  unfold CoreArithmeticNs2422.sumDef_520 at h
  split_ifs at h with hi
  · refine ⟨hi, ?_⟩
    obtain ⟨j, hj, h_le_hyp_7486⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hmem := Set.mem_of_indicator_ne_zero h_le_hyp_7486
    unfold CoreArithmeticNs2422.absDef_114 at hmem
    obtain ⟨h1, h2⟩ := hmem
    have hj' := Finset.mem_Ico.mp hj
    have hβ := g.val_fld_5168
    have hη := g.val_fld_6058
    constructor
    · have : g.β ≤ g.β * Real.exp (j * g.η) := by
        have : 1 ≤ Real.exp (j * g.η) := Real.one_le_exp (by positivity)
        nlinarith
      linarith
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le)
      have : ((j : ℝ) + 1) ≤ i₁ := by exact_mod_cast hj'.2
      nlinarith
  · exact absurd rfl h

theorem integral_le_of_prime_lem (p : ℕ) [Fact p.Prime] (g : CoreArithmeticNs2422) (L m h : ℕ) {ℓ : ℝ} (wd : ℝ)
    (hm : 1 ≤ m) (hℓ : 1 ≤ 200 * ℓ) (α i₀ i₁ : ℕ) :
    Cone.finrankSubmoduleLogDef p 1 (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) α (IsConvexMeasureEqZeroPred6 g L m ℓ wd μ)).toNNReal) (g.sumDef_520 i₀ i₁) ≤
      ∫ μ in Set.Ioi (0 : ℝ), (absDef_2 (2 ^ h) α (IsConvexMeasureEqZeroPred6 g L m ℓ wd μ) - g.sumDef_520 i₀ i₁ 0 μ) ^ 2 / μ := by
  obtain ⟨lo, hi, hlo, hsupp⟩ := convex_measure_ne_zero_lem_62 g L m wd hm hℓ
  have hβ := g.val_fld_5168
  have hst := convex_measure_eq_lem_396 g L m h ℓ wd α
  have key := sum_integral_le_of_measurable_prime_lem p 1 (lo := min lo g.β) (hi := max hi (g.β * Real.exp (i₁ * g.η)))
    (C := 1 + i₁) (lt_min hlo hβ) hst.1 (fun i => measurable_le_lem_28 g i₀ i₁ i)
    (fun i μ => ⟨(convex_measure_le_lem_2050 g L m h ℓ wd α i μ).trans (by have : (0 : ℝ) ≤ i₁ := (by positivity); linarith),
      (convex_measure_le_lem_1078 g i₀ i₁ i μ).trans (by linarith)⟩) ?_
  · refine key.trans (le_of_eq ?_)
    rw [Finset.sum_range_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    simp only [convexMeasureDef_644, ite_true, Real.coe_toNNReal _ (convex_measure_eq_zero_lem_234 _ _ _).1]
  · intro i μ coeff_ne_zero_of_val_lem
    rcases coeff_ne_zero_of_val_lem with coeff_ne_zero_of_val_lem | coeff_ne_zero_of_val_lem
    · unfold convexMeasureDef_644 at coeff_ne_zero_of_val_lem
      split_ifs at coeff_ne_zero_of_val_lem with matrix_linear_eq_zero_lem_1390
      · have hφ : IsConvexMeasureEqZeroPred6 g L m ℓ wd μ ≠ 0 := by
          intro h0
          apply coeff_ne_zero_of_val_lem
          show (absDef_2 (2 ^ h) α (IsConvexMeasureEqZeroPred6 g L m ℓ wd μ)).toNNReal = 0
          rw [h0, convex_measure_eq_zero_lem_556]
          simp
        obtain ⟨h1, h2⟩ := hsupp μ hφ
        exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
      · exact absurd rfl coeff_ne_zero_of_val_lem
    · obtain ⟨_, h1, h2⟩ := exp_eq_zero_lem_14 g i₀ i₁ i μ coeff_ne_zero_of_val_lem
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_right _ _)⟩

end AnalyticZeroFree.ConvexMeasureNs272
