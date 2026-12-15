import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasure1076Part3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 CoreArithmeticNs3666
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

private theorem core_arithmetic_le_lem_5092 {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ coreArithmeticDef_1102 t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [coreArithmeticDef_1102, pow_succ, div_eq_mul_inv]
  gcongr

private theorem core_arithmetic_le_lem_5240 {t : ℝ} (ht : 1 ≤ t) : coreArithmeticDef_1102 t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem core_arithmetic_eq_lem_948 : IsCoreArithmeticEqPred788 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide prop_fld_480 hj hz hzJ hε₁ hε₂ h_le_hyp_11480 h_le_hyp_440 h₁ h₂
  have ok := wide.ok
  have matrix_linear_ne_zero_lem_686 := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, h_eq_hyp_310⟩ := Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_162 (n := n) hA h₀ 4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, P s) → P s := fun h => Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 h s ok
  have h_eq_hyp_310 := ev h_eq_hyp_310
  have h_ne_zero_hyp_400 := ev (Arithmetic2.ConvexMeasureBoxNs.log_ne_lem n (C₀ := 10) (by omega))
  have hloc := ev (Arithmetic2.ConvexMeasureBoxNs.zmod_prop_lem_46 n h₀ 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)))
  have submoduleDef_50 := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3966 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (C₀ := 10) (by omega))
  obtain ⟨-, h_step_hyp_49996⟩ := ev Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676
  have hti := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2824 8 6 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288
  have hκ := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 2 7 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (by omega))
  have h_eq_hyp_502 := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3066 2 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)))
  obtain ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := ev Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518
  have h_eq_hyp_7530 := ev (Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.convex_measure_eventually_lem_4 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega))
  have matrix_eq_zero_lem_168 : 16 ≤ s.J := h_eq_hyp_7530.trans (core_arithmetic_prop_lem_1342.trans h_le_hyp_4776)
  obtain ⟨hQ, -, diff_on_diff_exists_lem_8⟩ := log_le_lem_674 (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.PolynomialRingsNs2238 j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => convex_measure_lt_lem_374 _ j
  have zero : ∀ p, (𝒮 p).T.PolynomialRingsNs2238 j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstants.PolynomialRingsNs2238, primeDef_64]
  set k := sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2 with hk
  have core_arithmetic_eq_lem_17984 := exp_abs_le_lem_14 (J := s.J) (z := z / 2 + s.CoreArithmeticNs2686 n 10) (by linarith) (by linarith) 0
  have sY := exp_abs_le_lem_14 (J := s.J) (z := z - Real.log (IsLogExpEventuallyPred z)) (by linarith) (by linarith) 1
  obtain ⟨polynomialRingsDef_94, hg, h_exp_le_hyp_114⟩ := h_ne_zero_hyp_400 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have artin_galois_exists_lem_838 : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ coeff_abs_eq_zero_lem s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ coeff_abs_eq_zero_lem s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, sum_exists_lem_32, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (coreArithmeticDef_22 k v) (by
    simpa [coreArithmeticDef_22] using (Nat.cast_le.2 v.2.le).trans artin_galois_exists_lem_838)
  choose E' h_exp_le_hyp_114 using h_exp_le_hyp_114
  choose E₁ E₂ deriv_norm_eventually_lem sum_ne_zero_of_abs_lem hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.PolynomialRingsNs2238 j 1) ((𝒮 p).T.G j) _ _
    (IsLogExpEventuallyPred z) (E' p) (convex_measure_lt_lem_284 _ hj m₁) (zero p ▸ convex_measure_lt_lem_284 _ hj m₀) (convex_measure_le_lem_1298 _ hj m₁) (zero p ▸ convex_measure_le_lem_1298 _ hj m₀) core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236 sY.core_arithmetic_eq_lem_236
    (submoduleDef_50 z _ (by linarith) polynomialRingsDef_94) (h_exp_le_hyp_114 p).1 (h_exp_le_hyp_114 p).2.1 (h_exp_le_hyp_114 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ core_arithmetic_eq_lem_17984
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureNs30 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, core_arithmetic_eq_lem_17984.core_arithmetic_eq_lem_236, sY.core_arithmetic_eq_lem_236, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    deriv_norm_eventually_lem, fun p v => convex_measure_prop_of_zmod_lem_120 (by linarith) (deriv_norm_eventually_lem p) (sum_ne_zero_of_abs_lem p) (hg v)⟩
  obtain ⟨w, log_height_finrank_le_lem_62, h_step_hyp_26672⟩ := fibre (Q := IsLogExpEventuallyPred z) U hA wide prop_fld_480 hj hQ (by linarith) hε₁ hε₂ h_le_hyp_11480 h_le_hyp_440
  have t1 : 1 ≤ coeff_abs_eq_zero_lem s := by linarith
  have h_eq_hyp_2792 := core_arithmetic_le_lem_5092 t1
  have h_lt_hyp_1872 := core_arithmetic_le_lem_5240 t1
  have matrix_linear_eq_lem_8308 : (coeff_abs_eq_zero_lem s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (coeff_abs_eq_zero_lem s)⁻¹ ^ 5 ≤ (coeff_abs_eq_zero_lem s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have h_le_hyp_12980 : 8 * s.convexMeasureDef_126 1 ≤ coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s) := hti.trans h_eq_hyp_2792
  have polynomial_rings_eq_lem_5442 : MatrixLinearNs108 s * Real.log (IsLogExpEventuallyPred z) ≤ s.lam * s.J :=
    mul_le_mul h_step_hyp_49996 (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have h_lt_hyp_1476 := pos 1
  have hfin := h_eq_hyp_310 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * coreArithmeticDef_1102 (coeff_abs_eq_zero_lem s)) _ _ w _ hj m₁ (by linarith) polynomialRingsDef_94 log_height_finrank_le_lem_62 ?_ h_step_hyp_26672 hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine Arithmetic2.ConvexMeasureBoxNs.convex_measure_prop_lem_1076 hfin le_rfl ?_
    have := convex_measure_le_lem (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using h_eq_hyp_502
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : coreArithmeticDef_1504 s 5 = (coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := rfl
    linarith

end Arithmetic2.E.CoreArithmeticNs3914
