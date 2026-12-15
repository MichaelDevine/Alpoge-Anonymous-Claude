module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart18
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart23
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureSubset
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart25
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe24
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

set_option maxHeartbeats 800000 in
theorem CombinatoricsGraphNs232.log_card_le_of_galois_lem_2 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * IsConvexMeasureLePred134 η (μ / l)).toNNReal) ∧
      w.ConvexMeasureNs74 ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := CombinatoricsGraphNs232.log_prime_le_of_galois_lem c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL val_fld_5846 hPL hLc h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094 hη h_le_hyp_12678 h_step_hyp_50598 hl hP h_mem_hyp_2040 h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by linarith
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, h_step_hyp_12964⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) coeff_ne_zero_of_val_lem
  set mvpolyPolyMvpolyDef_40 : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with h_le_hyp_11268
  have h_mem_hyp_3292 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ mvpolyPolyMvpolyDef_40 := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_12964 P hP'
    have h_le_hyp_11598 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ h_le_hyp_11598
      linarith
    exact h2.trans (Nat.le_ceil _)
  have h_lt_hyp_1002 : 0 < mvpolyPolyMvpolyDef_40 := by
    have := h_mem_hyp_3292 P₀ hP₀
    have h_step_hyp_8564 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < mvpolyPolyMvpolyDef_40 := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero mvpolyPolyMvpolyDef_40 := ⟨h_lt_hyp_1002.ne'⟩
  have h_le_hyp_7534 : (mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (mvpolyPolyMvpolyDef_40 : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := h_mem_hyp_2040 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have h_eq_hyp_5498 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have h_le_hyp_4054 : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have core_arithmetic_eq_lem_23628 : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, hX, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod q₁) (Z := fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := sum_eq_zero_of_submodule_card_lem (ZMod mvpolyPolyMvpolyDef_40) hX.1
  have hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) := convex_measure_iff_lem_102.2 ⟨hX, hY, hYX.symm⟩
  have h_mem_hyp_3206 : ∀ P ∈ ω.S, ∃ h_step_hyp_16430 γ₂ : ℝ → ℝ≥0, Measurable h_step_hyp_16430 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_hyp_16430 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_step_hyp_16430 μ - MatrixLinearNs370.matrixLinearDef_20 η l = MatrixLinearNs370.IsSuppAbsLePred η l μ) ∧
      ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.zmodPrimeZmodDef_2 P h_step_hyp_16430 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmodPrimeZmodDef_2 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.measurable_le_of_prime_lem_2 (hP P hP').1 (w.matrix_linear_mem_lem_64.1 P) hη h_le_hyp_12678 hl (hP P hP').2 h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038
  choose! h_step_hyp_16430 γ₂ hγ using h_mem_hyp_3206
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => core_arithmetic_prop_lem_2 (P : ℕ) (h_step_hyp_16430 P) μ / l.toNNReal) else 0
    with h_step_hyp_24744
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => core_arithmetic_prop_lem_2 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with h_step_hyp_50890
  have h_step_hyp_62658 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (core_arithmetic_prop_lem_2 (P : ℕ) γ) := by
    intro P γ h_step_hyp_26646
    unfold core_arithmetic_prop_lem_2
    rw [w.matrix_linear_mem_lem_64.1 P]
    exact h_step_hyp_26646.indicator measurableSet_Ioo
  have h_step_hyp_48528 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((core_arithmetic_prop_lem_2 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ h_le_hyp_5350 μ
    have hc : (core_arithmetic_prop_lem_2 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold core_arithmetic_prop_lem_2
      by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact h_le_hyp_5350 μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_ne_zero_hyp_608.le, div_le_iff₀ h_ne_zero_hyp_608]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_hyp_24744, hP', if_true]
      exact ((h_step_hyp_62658 P _ (hγ P hP').1).div_const _)
    · simp only [h_step_hyp_24744, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_hyp_50890, hP', if_true]
      exact ((h_step_hyp_62658 P _ (hγ P hP').2.1).div_const _)
    · simp only [h_step_hyp_50890, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_hyp_24744, hP', if_true]
      exact h_step_hyp_48528 P _ (hγ P hP').2.2.1 μ
    · simp only [h_step_hyp_24744, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_hyp_50890, hP', if_true]
      exact h_step_hyp_48528 P _ (hγ P hP').2.2.2.1 μ
    · simp only [h_step_hyp_50890, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * IsConvexMeasureLePred134 η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [h_step_hyp_24744, hP', if_true]
    exact convex_measure_eq_lem_2690 (w.matrix_linear_mem_lem_64.1 P) hη h_le_hyp_12678 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have h_step_hyp_3440 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      ConvexMeasureNs1140 (P : ℕ) γ ∧ ConvexMeasureNs1140 (P : ℕ) (core_arithmetic_prop_lem_2 (P : ℕ) γ) := by
    intro P γ h_step_hyp_26646 h_le_hyp_5350
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (h_le_hyp_5350 μ)
    have hcb : ∀ μ, core_arithmetic_prop_lem_2 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold core_arithmetic_prop_lem_2
      by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨h_step_hyp_26646, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨h_step_hyp_62658 P γ h_step_hyp_26646, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : towerBound → ZMod (P : ℕ)) (c : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
      MatrixLinearNs1134 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = PlacedTensorLiouville.MatrixLinearNs370.mvpolyPolyDef_42 e₁ e₂ (c : ℤ) := by
      funext ω
      simp [PlacedTensorLiouville.MatrixLinearNs370.mvpolyPolyDef_42]
    rw [h2]
    exact ConvexMeasureNs64.convex_measure_eq_lem_7176 he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : towerBound → ZMod (P : ℕ), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂) →
        IsConvexMeasureExistsPred82 (P : ℕ) (fun i => ((convexMeasureDef_106 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.zmod_eq_of_measurable_lem_2 P U fun ω => e₁ ω + ((convexMeasureDef_106 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.zmod_eq_of_measurable_lem_2 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmod_eq_of_measurable_lem_2 P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨h_card_eq_hyp_4, h_le_hyp_4158, h_step_hyp_37586, h2b, -, h_mem_hyp_2010⟩ := hγ P hP'
    obtain ⟨matrix_linear_eq_lem_10522, h_step_hyp_21546⟩ := h_step_hyp_3440 P _ h_card_eq_hyp_4 h_step_hyp_37586
    obtain ⟨p2, h_step_hyp_63338⟩ := h_step_hyp_3440 P _ h_le_hyp_4158 h2b
    have h_eq_hyp_2792 : MatrixLinearNs1134 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have core_arithmetic_eq_lem_20322 : MatrixLinearNs1134 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [h_step_hyp_24744, h_step_hyp_50890, hP', if_true]
    rw [convex_measure_eq_lem_5054, w.convex_measure_eq_of_prime_zmod_lem (hP P hP').1 (w.matrix_linear_mem_lem_64.1 P) h_ne_zero_hyp_608 matrix_linear_eq_lem_10522 h_step_hyp_21546 h_eq_hyp_2792,
      w.convex_measure_eq_of_prime_zmod_lem (hP P hP').1 (w.matrix_linear_mem_lem_64.1 P) h_ne_zero_hyp_608 p2 h_step_hyp_63338 core_arithmetic_eq_lem_20322]
    exact h_mem_hyp_2010 e₁ e₂ he
  have h_le_hyp_15202 : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_step_hyp_18170 := hc₂ w ω S G L l η q₁ mvpolyPolyMvpolyDef_40 U X Y f g hreg hL val_fld_5846 hPL h_le_hyp_15202 h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094 hη h_le_hyp_12678 hl hP h_mem_hyp_2040
    h_mem_hyp_3292 h_le_hyp_7534 hXY h_step_hyp_16730 val_fld_4958 hfg h
  have h_step_hyp_43654 : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_hyp_43654
  have h_step_hyp_45774 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_hyp_51094, fun P hP' => ?_⟩
    have := h_mem_hyp_2040 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_hyp_11598 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', h_step_hyp_10006⟩ := convex_measure_iff_lem_102.1 hXY
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω) := by
    have h1 := (Indep.wittSubspaceDef_454 hX' h_step_hyp_10006 fun y : ZMod mvpolyPolyMvpolyDef_40 => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω := by
      funext ω
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω)) :=
    hXY.1.convex_measure_eq_lem_7476 fun ω ω' e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e
      simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, e.1, e.2]
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have matrix_linear_le_lem_796 : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => convex_measure_prop_of_measurable_lem_30 (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using diff_on_diff_exists_lem_8 P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((convexMeasureDef_644 (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [convexMeasureDef_644, hm0, if_true]
        linarith [hb P μ]
      · simp only [convexMeasureDef_644, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have h_step_hyp_26500 : ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (f P)) := matrix_linear_le_lem_796 f hfm hfb
  have h_step_hyp_61692 : ConvexMeasureShapesNs ω S 1 (fun P (_ : Unit) => convexMeasureDef_644 (g P)) := matrix_linear_le_lem_796 g hgm hgb
  have hst : ConvexMeasureShapesNs ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => convexMeasureDef_644 (f P)) (fun (_ : Unit) => convexMeasureDef_644 (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using diff_on_diff_exists_lem_8 P hP'⟩
    · cases α with
      | inl a => exact (h_step_hyp_26500.1 P hP').1 a
      | inr a => exact (h_step_hyp_61692.1 P hP').1 a
    · cases α with
      | inl a => exact (h_step_hyp_26500.1 P hP').2 a m μ
      | inr a => exact (h_step_hyp_61692.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → towerBound → ZMod ((P : ℕ) ^ 1)),
      CombinatoricsGraphNs150 (tau_2 S) (Sum.elim E E')
        (Sum.elim (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) (fun _ => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω))) ∧
        Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω) o) (fun o α => E α o)) := by
    intro P hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := h_mem_hyp_2040 P hP'
      have h_le_hyp_4054 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have h_witt_hyp_30 : (P : ℕ) ^ 1 ≤ mvpolyPolyMvpolyDef_40 := by
      have h := h_mem_hyp_3292 P hP'
      have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ mvpolyPolyMvpolyDef_40 := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ mvpolyPolyMvpolyDef_40)
    obtain ⟨E₆, E'', hu, hi, h_step_hyp_46554, he''⟩ := zmod_ne_lem_24 hXY ((P : ℕ) ^ 1) hm₁ h_witt_hyp_30
    obtain ⟨h_step_hyp_43400, hu'', -⟩ := convex_measure_iff_lem_102.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with h_step_hyp_42056
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 hu'' hi e
    set E₂ : towerBound → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with h_step_hyp_29610
    have h_step_hyp_27450 : MatrixLinearNs1134 E₂ := h_coeff_eq_hyp_48.1
    have h_le_hyp_6204 : Indep E₂ (mvpoly_poly_eq_lem_28 (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) E₆) := h_coeff_eq_hyp_48.2
    have hi₂ : Indep E₆ E₂ := (h_le_hyp_6204.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)).symm
    have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E₂) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_43400, h_step_hyp_27450, hi₂⟩
    let core_arithmetic_exists_lem_182 : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := convex_measure_eq_lem_4042 hp core_arithmetic_exists_lem_182
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have h_ne_zero_hyp_1600 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_lt_hyp_1364 : (0 : ℝ) < mvpolyPolyMvpolyDef_40 := by exact_mod_cast h_lt_hyp_1002
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : tau_2 S = (S ^ 20)⁻¹ := by unfold tau_2; rw [inv_pow]
    have h_step_hyp_1450 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [h_step_hyp_1450, div_le_iff₀ h_ne_zero_hyp_1600]
      have h := h_mem_hyp_2040 P hP'
      have h_eq_hyp_5498 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have h_eq_hyp_4608 : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have h_step_hyp_36616 : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) h_eq_hyp_5498
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / mvpolyPolyMvpolyDef_40 ≤ (S ^ 20)⁻¹ / 4 := by
      rw [h_step_hyp_1450, div_le_iff₀ h_lt_hyp_1364]
      have h := h_mem_hyp_3292 P hP'
      have artin_galois_ne_zero_lem_586 : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_ne_zero_hyp_1600]
      have h_eq_hyp_9720 : (S ^ 20)⁻¹ / 2 * ((mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 40) = (mvpolyPolyMvpolyDef_40 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h_le_hyp_7534 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have h_le_hyp_12202 : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have h_step_hyp_57038 : card_abs_prod_le_lem (fun o => E₆ o ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 6 * core_arithmetic_iff_lem_206 Y ω)) o) ≤ tau_2 S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have h_step_hyp_9760 : card_abs_prod_le_lem (fun o => E₂ o ≠ matrixLinearDef_666 ((P : ℕ) ^ 1) (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω)) o) ≤ tau_2 S := by
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 := zmod_ne_lem_96 (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have h_lt_hyp_562 : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [h_step_hyp_42056, ZMod.coe_unitOfCoprime]
      have h_step_hyp_28424 : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [h_step_hyp_29610, h_lt_hyp_562]
      have h_eq_hyp_3634 : (mvpolyPolyDef_12 X fun ω => 2 * core_arithmetic_iff_lem_206 Y ω) = mvpolyPolyDef_12 X fun ω => ((2 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 Y ω := by
        simp
      rw [h_step_hyp_28424, h_eq_hyp_3634]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨polynomial_rings_le_lem_644, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact h_step_hyp_57038
      | inr _ => exact h_step_hyp_9760
    · refine h_le_hyp_6204.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have h_has_deriv_hyp_10 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_le_hyp_13062 : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_le_hyp_15202 h_ne_zero_hyp_608.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_hyp_18126
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_608.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_step_hyp_35236 := CombinatoricsGraphNs232.convex_measure_prop_of_prime_zmod_lem_14 hreg h_step_hyp_45774 IsConvexMeasureExistsPred82 hV₂ h_step_hyp_26500 hst hind hB he h_step_hyp_18170
  refine h_step_hyp_35236.mono' ?_ ?_
  · have h_le_hyp_14602 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans h_le_hyp_14602 (le_mul_of_one_le_right h_ne_zero_hyp_608.le h_le_hyp_13062)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end AnalyticZeroFree
