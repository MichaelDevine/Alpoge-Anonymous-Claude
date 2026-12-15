module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
import Proofs.MatrixLinear.CombinatoricsGraphNs618ConvexMeasureNe
import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs2882
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

private theorem matrix_linear_eq_of_matrix_lem_900 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    matrixMatrixDef_262 K t i l = (t i l : K) := by
  simp [matrixMatrixDef_262]

private def IsMatrixEqPred8 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def matrixLinearDef_1110 (w : CombinatoricsGraphNs232) {k : ℕ} (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) : MatrixLinearNs110.WittSubspaceNs624 w.A k where
  toData2 := D
  submoduleZmodDef_2 v := IsMatrixEqPred8 (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [matrix_linear_eq_of_matrix_lem_900]
    fin_cases i <;> fin_cases l <;> simp [IsMatrixEqPred8, convexMeasureDef_306]
  one v := by simp [IsMatrixEqPred8, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [IsMatrixEqPred8]

private theorem matrix_linear_le_of_log_abs_lem (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {k : ℕ} (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * IsLogPrimeInjEqZeroPred w.d (matrixLinearDef_1110 w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have h_le_hyp_1638 : 500 ≤ X := by rw [hX]; nlinarith only [core_arithmetic_exists_lem_758, hS]
  have h_le_hyp_540 : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have h_le_hyp_286 : T ≤ X := by
    have := h_le_hyp_540 T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, core_arithmetic_exists_lem_758, hT]
  have h_step_hyp_880 : (k : ℝ) ≤ X := by
    have := h_le_hyp_540 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have h_step_hyp_53190 : (0 : ℝ) ≤ (D.PolynomialRingsNs1248 : ℝ) := Nat.cast_nonneg _
  have h_eq_hyp_1778 : (D.PolynomialRingsNs1248 : ℝ) ≤ X := by
    have h1 : (D.PolynomialRingsNs1248 : ℝ) ≤ k * R := by
      unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (h_le_hyp_540 R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have h_le_hyp_6346 : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.convex_measure_eq_zero_lem_348 (hfin v)
  have h_step_hyp_56438 : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (h_le_hyp_540 B hB0 (by linarith only [hR1, hT]))
  have h_le_hyp_1782 : (1 : ℝ) ≤ ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (matrixLinearDef_1110 w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have h_le_hyp_196 : ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (diff_on_diff_exists_lem_8 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have h_log_hyp_368 : Real.log ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [h_le_hyp_1782]) h_le_hyp_196
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) h_le_hyp_286 2
    linarith only [h1, h2, h3, h_step_hyp_880]
  have h_step_hyp_54720 : Real.log (2 * ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) * (D.PolynomialRingsNs1248 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le h_step_hyp_53190 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [h_le_hyp_1782])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, h_log_hyp_368, h_eq_hyp_1778, h_le_hyp_1638]
  have hE : IsLogPrimeInjEqZeroPred w.d (matrixLinearDef_1110 w c D hg hfin) = 2 * (D.PolynomialRingsNs1248 : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) * (D.PolynomialRingsNs1248 : ℝ))) := rfl
  have h_step_hyp_61424 : 0 ≤ X := by linarith only [h_le_hyp_1638]
  have hA : (D.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) * (D.PolynomialRingsNs1248 : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left h_step_hyp_54720 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_step_hyp_53190 h_eq_hyp_1778 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.PolynomialRingsNs1248 : ℝ) ^ 2 *
      Real.log (2 * ((matrixLinearDef_1110 w c D hg hfin).H : ℝ) * (D.PolynomialRingsNs1248 : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, h_step_hyp_56438]
  have hB1 : IsLogPrimeInjEqZeroPred w.d (matrixLinearDef_1110 w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.PolynomialRingsNs1248 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.PolynomialRingsNs1248 : ℝ) ≤ 2 * X by linarith only [h_eq_hyp_1778])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have h_le_hyp_6192 : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [h_le_hyp_1638]
    have h_le_hyp_6742 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, h_le_hyp_6742, h5]
  have h_le_hyp_8968 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [h_le_hyp_1638]) (by norm_num)
  rw [div_le_iff₀ ω.val_fld_550]
  linarith only [hB1, h_le_hyp_6192, h_le_hyp_8968, hΛ]

theorem matrix_linear_prop_of_log_card_lem (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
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
    (k : ℝ) ^ 2 * sumDef_546 n b - 2 * k * sumIntegralDef_2 n (b none) (b (some (.inr j))) -
        (coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T + 10 * MatrixLinearNs540 ^ 2 * T + 1) ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  classical
  have core_arithmetic_exists_lem_758 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_2188 := ω.val_fld_550
  have hB0 : 0 ≤ B := le_trans (w.d.convex_measure_eq_zero_lem_348 (hfin ⟨0, by omega⟩)) (hD _)
  set E := matrixLinearDef_1110 w c D hg hfin with h_step_hyp_46612
  have h_step_hyp_41356 : 2 * IsLogPrimeInjEqZeroPred w.d E / ω.Λ ≤ 1 / 4 :=
    matrix_linear_le_of_log_abs_lem w c D hg hfin hT hk (by nlinarith only [prop_fld_186]) hB0 hR hD diff_on_diff_exists_lem_8 hΛ
  have h_eq_hyp_9230 : ω.ConvexMeasureNs2124 (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
        dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.matrix_linear_mem_lem_1724 _ _ _ fun v _ => val_fld_5684 v
  have h_step_hyp_34028 : ε + ∑ _v : Fin k, ε + 2 * IsLogPrimeInjEqZeroPred w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, h_step_hyp_41356, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, h_step_hyp_41356, h0]
  obtain ⟨P, h_step_hyp_36616, ⟨hinj, h_step_hyp_37070⟩, h_step_hyp_4520⟩ :=
    ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω prop_fld_2334 h_eq_hyp_9230)
      (prime_inj_ne_zero_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω E).2) h_step_hyp_34028
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P h_step_hyp_36616
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78⟩ := prop_fld_166 P h_step_hyp_36616
  have h_le_hyp_7030 : 0 ≤ e₁ :=
    le_trans dist_nonneg (h_step_hyp_37070 ⟨0, by omega⟩ (Finset.mem_univ _) h_mvpoly_poly_hyp_118 h_ideal_hyp_78)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_step_hyp_44064
  have h_inj_hyp_128 : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have h_card_hyp_158 : N'.card = k := by
    rw [h_step_hyp_44064, Finset.card_image_of_injective _ h_inj_hyp_128]
    simp
  have h_step_hyp_11080 := core_arithmetic_prop_of_log_card_lem_4 (w.sys P h_step_hyp_8564) j b N' w.matrix_linear_mem_lem_64 (by linarith only [hT]) (hn P h_step_hyp_36616) hcard hb val_fld_3706
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prop_fld_2134 P h_step_hyp_36616)⟩) hint
    (by simp [h_step_hyp_44064]) (by rw [h_card_hyp_158]; exact hk) (by rw [h_card_hyp_158]; exact val_fld_2332) hlo hlh hhi h_mvpoly_poly_hyp_118 h_ideal_hyp_78.1
  obtain ⟨hcong, hnorm, h_mem_hyp_2010, -⟩ := h_step_hyp_11080
  set x := zmodDef_344 (w.sys P h_step_hyp_8564) n b h_mvpoly_poly_hyp_118 none (some (.inr j)) with h_step_hyp_6264
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (PrimeZmodPrimeStruct P) := PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)
  let nd : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp h_inj_hyp_128
  have artin_galois_le_lem_3434 : ∀ v, mvpolyPolySumDef_34 (E.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [nd, ρ, PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem, mvpolyPolySumDef_34, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, h_step_hyp_46612, matrixLinearDef_1110, IsMatrixEqPred8]
  let z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.primeDef_126 P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.primeDef_126 P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [h_step_hyp_44064, Finset.map_eq_image, Finset.image_image]
    rfl
  have h_le_hyp_9902 := h_step_hyp_4520 nd hnd artin_galois_le_lem_3434 z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at h_le_hyp_9902
  let zc : OnePoint (PrimeZmodPrimeStruct P) → (w.core P).W'.M.F := fun t => IsPrimeExistsPred20 x (Function.invFun ρ t)
  let z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F := fun t => (w.core P).convexMeasureDef_4 (zc t)
  have h_step_hyp_6418 : ∀ v, z' (nd v) = (w.core P).convexMeasureDef_4 (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).convexMeasureDef_4 (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_step_hyp_62284 : ∀ v, z' (nd v) =
      w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 h_mvpoly_poly_hyp_118 none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [h_step_hyp_6418, CombinatoricsGraphNs232.convex_measure_eq_of_zmod_lem_160 w P h_step_hyp_8564]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := by linarith only [prop_fld_806]
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  have hx0 : norm_integral_eq_of_measurable_lem (x 0) ≤ MatrixLinearNs540 * T := by
    have hF : (fun o α => zmodZmodDef_24 h_mvpoly_poly_hyp_118 none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => h_mvpoly_poly_hyp_118 α o := by
      funext o α
      simp [zmodZmodDef_24]
    have h1 := Cone.log_card_le_lem_150 (w.sys P h_step_hyp_8564) hb (ϱ := MatrixLinearNs540.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_le_hyp_5542).2 (val_fld_3706 α 0 μ)) h_ideal_hyp_78.1
    have h_ne_zero_hyp_2016 : x 0 = Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h_step_hyp_8564) n b fun o α => h_mvpoly_poly_hyp_118 α o := by
      rw [h_step_hyp_6264, zmodDef_344, hF]
    rw [h_ne_zero_hyp_2016]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_le_hyp_5542]
    refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_5542
    have h_log_le_hyp_12 : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P h_step_hyp_36616) h_log_le_hyp_12 val_fld_2864
      _ = T := Real.sqrt_mul_self val_fld_2864
  have hxs : ∀ s, norm_integral_eq_of_measurable_lem (x s) ≤ MatrixLinearNs540 * T := by
    intro s
    have e : norm_integral_eq_of_measurable_lem (x s) = norm_integral_eq_of_measurable_lem (x 0) :=
      (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have card_prod_le_lem_28 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) ≤ k * (MatrixLinearNs540 * T) := by
    have h1 := sum_eq_zero_lem_60 (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [sum_eq_zero_lem_204] at h1
    calc norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) = dist (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, MatrixLinearNs540 * T := Finset.sum_le_sum fun v _ => by
          rw [h_step_hyp_6418]
          show norm_integral_eq_of_measurable_lem _ ≤ _
          rw [((w.core P).convex_measure_eq_lem_6734 (x (c v)) 0).2]
          exact hxs _
      _ = k * (MatrixLinearNs540 * T) := by simp
  have hdist : dist (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := sum_eq_zero_lem_60 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, h_step_hyp_62284 v]
          exact h_step_hyp_37070 v (Finset.mem_univ _) h_mvpoly_poly_hyp_118 h_ideal_hyp_78
      _ = k * e₁ := by simp
  have artin_galois_ne_zero_lem_154 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) = norm_integral_eq_of_measurable_lem (PlacedTensorLiouville.MatrixLinearNs370.zmodDef_6 (P : ℕ) N' (IsPrimeExistsPred20 x) OnePoint.infty) := by
    have hhom : convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0 = (w.core P).convexMeasureDef_4 (convexMeasureDef_844 (P : ℕ) (N'.map ρ) zc s0) :=
      convex_measure_prop_lem_1358 (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).matrixLinearDef_900 Unit)
    rw [hhom, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
    rfl
  have h_eq_hyp_390 : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prop_fld_2134 P h_step_hyp_36616)⟩
  have h_le_hyp_12420 := (convex_measure_eq_of_prime_lem_50 (p := (P : ℕ)) w.matrix_linear_mem_lem_64 b hb h_eq_hyp_390).1
  have h_step_hyp_45194 := convex_measure_eq_of_prime_lem_32 (p := (P : ℕ)) w.matrix_linear_mem_lem_64 (b none) (b (some (.inr j))) (hb _) (hb _)
    (h_eq_hyp_390 none) (h_eq_hyp_390 _)
  have h_sum_hyp_8 : 0 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold coreArithmeticDef_1238 coreArithmeticDef_620
    positivity
  have hL : (k : ℝ) ^ 2 * sumDef_546 n b - 2 * k * sumIntegralDef_2 n (b none) (b (some (.inr j))) ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := h_mem_hyp_2010 OnePoint.infty
    rw [h_card_hyp_158, h_le_hyp_12420, h_step_hyp_45194, ← artin_galois_ne_zero_lem_154] at h
    exact h
  have h_eq_hyp_1724 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 + 1 := h_le_hyp_9902
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) := convex_measure_eq_zero_lem_728 _
  have ha0 : 0 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) := convex_measure_eq_zero_lem_728 _
  have matrix_eq_lem_2288 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) = dist (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) = dist (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have polynomial_rings_eq_lem_5740 : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_7030
  have hsq : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [matrix_eq_lem_2288]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) * (norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z s0))]
  have h_step_hyp_52142 : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (MatrixLinearNs540 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right card_prod_le_lem_28 polynomial_rings_eq_lem_5740
  have hpos : 0 ≤ (k : ℝ) ^ 2 * MatrixLinearNs540 * T * (98 * e₁ + 300) := by positivity
  have h_lt_hyp_114 : 0 ≤ MatrixLinearNs540 ^ 2 * T := by positivity
  linarith only [hL, hsq, h_step_hyp_52142, h_eq_hyp_1724, h_sum_hyp_8, hpos, h_lt_hyp_114]

end AnalyticZeroFree.CoreArithmeticNs2882
