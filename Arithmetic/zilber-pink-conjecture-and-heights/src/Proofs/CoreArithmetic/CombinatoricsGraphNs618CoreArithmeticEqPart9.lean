module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart3
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure192
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Smul
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
import Proofs.PolynomialRings.CombinatoricsGraphNs618AlgebraCoreArithmeticEq
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2882
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

private theorem core_arithmetic_eq_of_prime_lem_74 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (MatrixLinearNs2220 : WittSubspaceNs122) :
    w.A.primeDef_126 P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P) := by
  unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
  rw [convex_measure_eq_lem_3732, MatrixLinearNs110.witt_subspace_eq_of_prime_lem_82 _ _ (convex_measure_eq_lem_3806 _)]

private theorem core_arithmetic_eq_of_prime_lem_8 (w : CombinatoricsGraphNs232) (P : Nat.Primes) (MatrixLinearNs2220 : WittSubspaceNs122) :
    (w.core P).convexMeasureDef_4 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.core P).W') = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P) := by
  unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
  rw [Core.convex_measure_eq_lem_3386]
  congr 1
  exact (w.core P).F _ (convex_measure_eq_lem_3806 _)

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

private theorem convex_measure_prop_lem_674 {A : MatrixLinearNs110} {y : A.M.F} {r : ℕ} (hy : ConvexMeasureNs836 y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : ConvexMeasureNs1194 y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have log_height_le_lem_26 : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [log_height_le_lem_26]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have matrix_linear_eq_zero_lem_1486 : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast matrix_linear_eq_zero_lem_1486) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem core_arithmetic_eq_of_prime_zmod_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → towerBound → ZMod m} (hE : MatrixLinearNs1134 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    MatrixLinearNs1134 fun o α => zmodZmodDef_24 E i j' s α o := by
  have h := PlacedTensorLiouville.Heights.CombinatoricsGraphNs638.core_arithmetic_eq_lem_11714 hE hij (isUnit_one (M := ZMod m)) s
  simpa only [zmodZmodDef_24, one_mul] using h

private theorem core_arithmetic_eq_lem_13024 {K : Type} [Field K] (W : ConvexMeasureNs210 K) (MatrixLinearNs2220 : WittSubspaceNs122) :
    norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) := by
  have hnt : MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W ⊞₂ MatrixLinearNs2220.top W = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := W) MatrixLinearNs2220
  have hsq : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) ^ 2 + 2 * tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W) = 0 := by
    rw [← convex_measure_le_lem_3988, hnt, convex_measure_iff_lem_362]; ring
  have hip := abs_le_lem_606 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W)
  have IsSumExistsPred28 : -(norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) * norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W)) ≤ tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W) := by
    linarith [neg_abs_le (tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) (MatrixLinearNs2220.top W))]
  have h1 : (norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) - norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 W) - norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem core_arithmetic_eq_lem_18892 {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    sumDef_352 n b = sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) + (IsPrimeSumIntegralNeZeroPred n (b none) +
      sumDef_352 n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold sumDef_352
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem core_arithmetic_le_lem_6728 {X S CoreArithmeticNs2000 T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (val_fld_5822 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (h_step_hyp_60686 : CoreArithmeticNs2000 ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * CoreArithmeticNs2000 ≤ T * Λ := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * CoreArithmeticNs2000 ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left h_step_hyp_60686 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_le_hyp_6862 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left h_le_hyp_6862 val_fld_5822
  linarith only [h1, h2, h4, hΛ, h5]

private theorem log_le_lem_516 {X S B T CombinatoricsGraphNs140 CoreArithmeticNs834 m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : CombinatoricsGraphNs140 ≤ B) (h_step_hyp_13630 : CoreArithmeticNs834 ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    CombinatoricsGraphNs140 + CoreArithmeticNs834 + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have diff_on_diff_exists_lem_8 : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact diff_on_diff_exists_lem_8.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this h_step_hyp_61424
      _ = X ^ 7 := by ring
  have h_le_hyp_6192 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, h_le_hyp_6192, hDz, h_step_hyp_13630, hB, hT]

theorem core_arithmetic_prop_of_log_card_lem_8 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (prop_fld_186 : MatrixLinearNs540 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (hc : Function.Injective c) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ MatrixLinearNs2220 : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.A.toConvexMeasureNs210) ^ 2 ≤ 3 * T → ∀ v,
      -(sumDef_352 n (fun b' : σ₁ => b (some (.inr b'))) + (IsPrimeSumIntegralNeZeroPred n (b none) +
        sumDef_352 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        tensorLiouvilleDef_126 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
  intro MatrixLinearNs2220 htop v
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith only [hT]
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_3762 : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [prop_fld_1940]) hε0.le
      linarith only [h5, hε]
  have h_step_hyp_1058 : 1 ≤ MatrixLinearNs540 := by linarith only [prop_fld_806]
  have hR1 : 1 ≤ R := by linarith only [prop_fld_186, show 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity]
  have hnN : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.A.toConvexMeasureNs210) := core_arithmetic_eq_lem_13024 _ MatrixLinearNs2220
  have h_le_hyp_10726 : 0 ≤ norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := convex_measure_eq_zero_lem_728 _
  have h_step_hyp_62606 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have h_step_hyp_11254 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ T := by
    have h_le_hyp_5804 : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ h_le_hyp_10726 (by linarith only [hT]) two_ne_zero).1 (h_step_hyp_62606.trans h_le_hyp_5804)
  have h_le_hyp_7456 : 1 ≤ MatrixLinearNs540 * T := by nlinarith only [h_step_hyp_1058, val_fld_5822]
  have h_le_hyp_5704 : MatrixLinearNs540 * T ≤ R := by
    have : MatrixLinearNs540 * T ≤ (MatrixLinearNs540 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [h_le_hyp_7456]) h_le_hyp_7456
    linarith only [this, prop_fld_186, show (MatrixLinearNs540 * T) ^ 2 = MatrixLinearNs540 ^ 2 * T ^ 2 by ring]
  have h_mem_hyp_2100 : norm_integral_eq_of_measurable_lem (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, h_step_hyp_46222, hP₀⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (val_fld_5684 v) (lt_of_le_of_lt h_le_hyp_3762 (by norm_num))
    obtain ⟨E₀, h_step_hyp_40588⟩ := prop_fld_166 P₀ h_step_hyp_46222
    have h7 := ω.prop_fld_2172 P₀ h_step_hyp_46222
    have hd := hP₀ E₀ h_step_hyp_40588
    have hU := core_arithmetic_eq_of_prime_zmod_lem_6 h_step_hyp_40588.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.log_card_le_lem_150 P₀ h7 hb (ϱ := MatrixLinearNs540.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (val_fld_3706 α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have h_ne_zero_hyp_608 : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have mvpoly_poly_tot_deg_le_lem_206 : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ h_step_hyp_46222) h_ne_zero_hyp_608 (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt mvpoly_poly_tot_deg_le_lem_206
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have h_eq_hyp_1950 : ((MatrixLinearNs540.toNNReal : ℝ≥0) : ℝ) = MatrixLinearNs540 := Real.coe_toNNReal _ (by linarith only [h_step_hyp_1058])
    rw [h_eq_hyp_1950] at hnl
    have h_sum_hyp_246 : norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P₀ n b (zmodZmodDef_24 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ MatrixLinearNs540 * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [h_step_hyp_1058]))
    have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P₀ (D.z v)) ≤ e₁ + MatrixLinearNs540 * T := by
      generalize w.ideal_mem_of_mvpoly_poly_lem P₀ n b (zmodZmodDef_24 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd h_sum_hyp_246
      have h1 := dist_triangle (w.A.primeDef_126 P₀ (D.z v)) L 0
      have e1 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P₀ (D.z v)) = dist (w.A.primeDef_126 P₀ (D.z v)) 0 := rfl
      have e2 : norm_integral_eq_of_measurable_lem L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, h_sum_hyp_246, e2]
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584] at h_eq_hyp_6180
    linarith only [h_eq_hyp_6180, he₁, h_step_hyp_1058, val_fld_5822, h_le_hyp_5704, show MatrixLinearNs540 ≤ MatrixLinearNs540 * T from le_mul_of_one_le_right (by linarith only [h_step_hyp_1058]) val_fld_5822]
  set X : ℝ := R + B + T + 100 with h_step_hyp_53260
  have hB0 : 0 ≤ B := le_trans (w.d.convex_measure_eq_zero_lem_348 (hfin v)) (hD v)
  have h_le_hyp_9488 : 100 ≤ X := by linarith only [h_step_hyp_53260, hR1, hB0, hT]
  have h_step_hyp_61424 : 0 < X := by linarith only [h_le_hyp_9488]
  set e' : ℝ := 1 / (16 * X) with h_step_hyp_45208
  have he'0 : 0 < e' := by positivity
  have h_le_hyp_1266 : e' ≤ 1 := by
    rw [h_step_hyp_45208, div_le_one (by positivity)]; linarith only [h_le_hyp_9488]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have h_eq_hyp_2828 : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have h_le_hyp_14942 : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, h_le_hyp_9488]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [h_eq_hyp_2828, h_le_hyp_9488])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with h_step_hyp_59250
  have prop_fld_1244 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) h_eq_hyp_2828
  set S : ℝ := 200 * X ^ 3 with h_step_hyp_43226
  have h_le_hyp_8760 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    nlinarith only [this, h_step_hyp_61424]
  have h_eq_hyp_6110 := artin_galois_prop_lem_1686 w MatrixLinearNs2220 val_fld_5822 he'0 h_le_hyp_1266 h_step_hyp_11254
  obtain ⟨y, polynomial_rings_eq_lem_7266, h_step_hyp_32508, h_step_hyp_13630, hdy, -⟩ := w.abs_le_lem_1328 h_eq_hyp_6110 prop_fld_1244
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [h_step_hyp_45208]; field_simp; ring
    have h_le_hyp_286 : T ≤ X := by linarith only [h_step_hyp_53260, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_hyp_286 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_hyp_9488])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    rw [h1, h_step_hyp_43226]
    nlinarith only [h2, h3, h4, h_step_hyp_61424]
  have h_step_hyp_33860 : ConvexMeasureNs1194 y δ S := convex_measure_prop_lem_192 h_step_hyp_32508 hyS
  have h_norm_le_hyp_160 : ConvexMeasureNs1194 (D.z v) δ S := by
    rw [h_step_hyp_59250]
    refine convex_measure_prop_lem_674 (D.int v) hm1 ?_
    linarith only [hR v, h_step_hyp_53260, hB0, hT, h_le_hyp_8760, h_step_hyp_43226]
  have h_le_hyp_6056 : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [h_le_hyp_9488])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [h_le_hyp_9488])
    linarith only [h3, h4, h_step_hyp_43226]
  obtain ⟨-, h_step_hyp_30604, -⟩ := w.artin_galois_le_of_log_sum_lem_2 prop_fld_1244 h_le_hyp_6056 (hfin v) polynomial_rings_eq_lem_7266 h_norm_le_hyp_160 h_step_hyp_33860
  set CoreArithmeticNs2000 : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with h_step_hyp_10834
  have hK0 : 0 < T / (4 * S) := by positivity
  have artin_galois_eq_lem_782 := ω.core_arithmetic_lt_of_log_prime_lem (fun P => w.A.suppSumDef P (D.z v) y) (fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _) hK0 (h_step_hyp_30604 ω.S)
  have h_step_hyp_60686 : CoreArithmeticNs2000 ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have h_le_hyp_286 : T ≤ X := by linarith only [h_step_hyp_53260, hR1, hB0]
    have hBX : B ≤ X := by linarith only [h_step_hyp_53260, hR1, hT]
    have := log_le_lem_516 (m := (m : ℝ)) h_le_hyp_9488 h_step_hyp_43226 hBX h_le_hyp_286 (hD v) h_step_hyp_13630 (by exact_mod_cast hm1) h_le_hyp_14942
    exact this
  have h_step_hyp_48318 : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ h_step_hyp_61424.le ?_ 80) hΛ
    nlinarith only [h_step_hyp_61424, prop_fld_1940]
  have h_dvd_hyp_98 := core_arithmetic_le_lem_6728 h_le_hyp_9488 h_step_hyp_43226 val_fld_5822 h_step_hyp_48318 h_step_hyp_60686
  have h_step_hyp_34028 : CoreArithmeticNs2000 / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have h_le_hyp_6862 : 0 < ω.Λ := ω.val_fld_550
    have h_le_hyp_94 : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ h_le_hyp_94]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [h_dvd_hyp_98, show CoreArithmeticNs2000 * (8 * S) = 8 * S * CoreArithmeticNs2000 by ring]
  obtain ⟨P, h_step_hyp_36616, h_step_hyp_29938, h_step_hyp_25376⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (val_fld_5684 v) artin_galois_eq_lem_782) (by linarith only [h_step_hyp_34028, h_le_hyp_3762])
  obtain ⟨E, hE⟩ := prop_fld_166 P h_step_hyp_36616
  have h7 := ω.prop_fld_2172 P h_step_hyp_36616
  have hd := h_step_hyp_29938 E hE
  have h_le_hyp_7030 : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := core_arithmetic_eq_of_prime_zmod_lem_6 hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.sum_le_lem_228 (w.sys P h7) hb hU MatrixLinearNs2220
  have h_sum_hyp_258 : ∑ α, Cone.mass_2 P n (b α) = sumDef_352 n b := by
    have := (convex_measure_eq_of_prime_lem_50 w.matrix_linear_mem_lem_64 b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prop_fld_2134 P h_step_hyp_36616)⟩)).2
    exact this
  have h_le_hyp_1672 : tensorLiouvilleDef_126 (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≥ -sumDef_352 n b := by
    rw [w.convex_measure_eq_of_zmod_lem_160 P h7, ← core_arithmetic_eq_of_prime_lem_8 w P MatrixLinearNs2220, ((w.core P).convex_measure_eq_lem_6734 _ _).1, ← h_sum_hyp_258]
    exact hneg
  generalize w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd h_le_hyp_1672
  have h_le_hyp_10590 : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    rw [← core_arithmetic_eq_of_prime_lem_74, MatrixLinearNs110.convex_measure_eq_lem_3584]
  have hnz : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (D.z v)) = norm_integral_eq_of_measurable_lem (D.z v) := MatrixLinearNs110.convex_measure_eq_lem_3584 _ _
  have h2 := abs_le_lem_896 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) (w.A.primeDef_126 P (D.z v)) L
  have h3 := (ConvexMeasureNs62.convex_measure_le_of_prime_lem_20 w.d prop_fld_1244 (hfin v) polynomial_rings_eq_lem_7266 h_norm_le_hyp_160 h_step_hyp_33860 P).2
  have h4 := abs_le_lem_896 (w.A.primeDef_126 P (D.z v)) (w.A.primeDef_126 P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P))
  have h5 := abs_le_lem_896 (D.z v) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) y
  have hdr : dist (w.A.primeDef_126 P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    rw [← core_arithmetic_eq_of_prime_lem_74]; exact w.core_arithmetic_le_of_prime_lem_46 P _ _
  have hdist : dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, h_step_hyp_45208]
  have h_eq_hyp_6500 : norm_integral_eq_of_measurable_lem (D.z v) ≤ 2 * X := by linarith only [h_mem_hyp_2100, h_step_hyp_53260, hB0, hT]
  have hA : norm_integral_eq_of_measurable_lem (D.z v) * dist y (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ 3 / 8 := by
    have := mul_le_mul h_eq_hyp_6500 hdist dist_nonneg (by linarith only [h_step_hyp_61424])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ e₁ * T := mul_le_mul_of_nonneg_left h_step_hyp_11254 h_le_hyp_7030
  have hC : 4 * S * w.A.suppSumDef P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using h_step_hyp_25376)
    linarith only [this, show w.A.suppSumDef P (D.z v) y * (4 * S) = 4 * S * w.A.suppSumDef P (D.z v) y by ring]
  have hD1 : dist (w.A.primeDef_126 P (D.z v)) L ≤ e₁ := hd
  have hB' : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) * dist (w.A.primeDef_126 P (D.z v)) L ≤ e₁ * norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    rw [h_le_hyp_10590, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 h_le_hyp_10726
  have hA' : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (D.z v)) * dist (w.A.primeDef_126 P y) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (convex_measure_eq_zero_lem_728 _)).trans hA
  have h_step_hyp_55504 : norm_integral_eq_of_measurable_lem (D.z v) * dist (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [convex_measure_eq_lem_500 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) (w.A.primeDef_126 P (D.z v)), convex_measure_eq_lem_500 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) L] at h2
  rw [← core_arithmetic_eq_lem_18892]
  have h2' := (abs_le.1 h2).1
  have h_eq_hyp_1048 := (abs_le.1 h4).1
  have h_step_hyp_6076 := (abs_le.1 h5).1
  have h_step_hyp_45116 : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [h_le_hyp_7030, val_fld_5822]
  linarith only [h_le_hyp_1672, h2', h3, h_eq_hyp_1048, h_step_hyp_6076, hA', h_step_hyp_55504, hB, hB', hC, h_step_hyp_45116]

end AnalyticZeroFree.CoreArithmeticNs2882
