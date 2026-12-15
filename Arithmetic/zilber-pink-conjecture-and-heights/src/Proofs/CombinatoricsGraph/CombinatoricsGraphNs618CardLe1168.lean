module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodZmod194
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ZmodZmodEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardLeLog
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem CombinatoricsGraphNs152.card_le_lem_1168 {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ tensorLiouvilleDef_126 a (u k)) (hM : core_arithmetic_prop_lem_1546 s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem M ^ 2) / 2 - tensorLiouvilleDef_126 a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, tensorLiouvilleDef_126 a (u k) := Finset.sum_le_sum hu
  have h2 := abs_sum_le_lem_160 a s u
  have h3 := convex_measure_le_lem_3684 a (core_arithmetic_prop_lem_1546 s u) v'
  rw [hM] at h3
  have h4 : tensorLiouvilleDef_126 a M ≤ (norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem M ^ 2) / 2 := by
    have := abs_le_lem_16 a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem CombinatoricsGraphNs152.combinatorics_graph_prop_lem_1596 {Y : Type} [MulAction ↥convexMeasureDef_312 Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] [IsIsometricSMul ↥convexMeasureDef_312 Y]
    [SMulCommClass ↥convexMeasureDef_312 ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x y : Y} (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x)
    (hy : MatrixLinearNs370.ConvexMeasureConeNs2 Z y) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (x ⊞₂ y) := fun g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

theorem CombinatoricsGraphNs152.combinatorics_graph_prop_lem_874 {Y : Type} [MulAction ↥convexMeasureDef_312 Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] [IsIsometricSMul ↥convexMeasureDef_312 Y]
    [SMulCommClass ↥convexMeasureDef_312 ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {x : Y} (c : ℝ≥0) (hx : MatrixLinearNs370.ConvexMeasureConeNs2 Z x) :
    MatrixLinearNs370.ConvexMeasureConeNs2 Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem CombinatoricsGraphNs152.combinatorics_graph_prop_lem_486 {Y : Type} [MulAction ↥convexMeasureDef_312 Y] [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] [IsIsometricSMul ↥convexMeasureDef_312 Y]
    [SMulCommClass ↥convexMeasureDef_312 ℝ≥0 Y] {Γ : Type} {Z : towerBound → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, MatrixLinearNs370.ConvexMeasureConeNs2 Z (u i)) : MatrixLinearNs370.ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := fun g hg => by
  rw [abs_eq_lem_178]; congr 1; funext i; exact hu i g hg

theorem CombinatoricsGraphNs152.convex_measure_eq_zero_lem_772 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s u).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => simp [FilteredRingGrading.convex_measure_eq_zero_lem_854]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, ih, hu, add_zero]

theorem CombinatoricsGraphNs152.core_arithmetic_prop_lem_2646 {Γ Δ : Type} {Y : towerBound → Δ} {Z : towerBound → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : IsConvexMeasureEqPred184 Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem CombinatoricsGraphNs152.combinatorics_graph_prop_of_abs_sum_lem_6 {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T IsMatrixLinearIffPred88 σ₀ schemesCurvesDef_408 κ₁ κ₂ A B G F matrixLinearDef_936 : ℝ}
    (Lv CoreArithmeticNs2740 h_step_hyp_58836 : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (h_step_hyp_920 : 0 ≤ IsMatrixLinearIffPred88) (hLP : IsMatrixLinearIffPred88 ≤ T) 
    (h_step_hyp_62280 : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (h_step_hyp_41162 : 0 ≤ σ₀)
    (h_ne_zero_hyp_34 : 0 ≤ schemesCurvesDef_408) (hS2 : ∀ α, CoreArithmeticNs2740 α ≤ 4 * T) (h_step_hyp_22042 : ∀ α, h_step_hyp_58836 α ≤ κ₂) (h_step_hyp_62574 : ∀ α, |h_step_hyp_58836 α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (CoreArithmeticNs2740 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_hyp_58836 α + n * IsMatrixLinearIffPred88))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (h_sum_hyp_46 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * schemesCurvesDef_408) * B + A * (√(Fintype.card σ : ℝ) * schemesCurvesDef_408))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : matrixLinearDef_936 ≤ G) :
    matrixLinearDef_936 ≤ ∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + schemesCurvesDef_408)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with h_step_hyp_33144
  have val_fld_5594 : 0 ≤ C := by positivity
  have val_fld_2864 : 0 ≤ T := by linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (IsMatrixLinearIffPred88 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have coreArithmeticDef_2274 : ((n : ℝ) * (s α * (IsMatrixLinearIffPred88 + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((CoreArithmeticNs2740 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_hyp_58836 α + n * IsMatrixLinearIffPred88 + (n * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * IsMatrixLinearIffPred88 + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - IsMatrixLinearIffPred88) + 2 * (s α * IsMatrixLinearIffPred88) + n * (κ₂ - h_step_hyp_58836 α) + 2 * (n * s α * κ₁) + (2 * T - CoreArithmeticNs2740 α / 2) := by ring
    have p1 : 0 ≤ s α * IsMatrixLinearIffPred88 := mul_nonneg (hs0 α) h_step_hyp_920
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - h_step_hyp_58836 α) := mul_nonneg core_arithmetic_le_lem_1142.le (sub_nonneg.mpr (h_step_hyp_22042 α))
    have core_arithmetic_ne_zero_lem_70 : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg core_arithmetic_le_lem_1142.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * schemesCurvesDef_408) * B + A * (√C * schemesCurvesDef_408)) ≤ ∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left core_arithmetic_le_lem_1142]
    have h : (n : ℝ) * (∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (IsMatrixLinearIffPred88 + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have h_eq_hyp_76 : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt val_fld_5594, Real.sq_sqrt val_fld_2864]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have coreArithmeticDef_2274 : ((n : ℝ) + 3) ^ 2 * T - (CoreArithmeticNs2740 α + (n : ℝ) ^ 2 * Lv α + 2 * n * h_step_hyp_58836 α + n * IsMatrixLinearIffPred88) =
          (4 * T - CoreArithmeticNs2740 α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - h_step_hyp_58836 α) + n * (T - IsMatrixLinearIffPred88) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (h_step_hyp_62280 α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - h_step_hyp_58836 α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (h_step_hyp_62574 α)).2)
      have core_arithmetic_ne_zero_lem_70 : 0 ≤ (n : ℝ) * (T - IsMatrixLinearIffPred88) := mul_nonneg core_arithmetic_le_lem_1142.le (sub_nonneg.mpr hLP)
      have matrix_linear_le_lem_512 : 0 ≤ (n : ℝ) * T := mul_nonneg core_arithmetic_le_lem_1142.le val_fld_2864
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt val_fld_2864]
  have prop_fld_1244 : 0 ≤ √C * (σ₀ + n * schemesCurvesDef_408) := by positivity
  have he : √C * (σ₀ + n * schemesCurvesDef_408) * B + A * (√C * schemesCurvesDef_408) ≤ C * (10 * n * T * (σ₀ + schemesCurvesDef_408)) := by
    have h1 : √C * (σ₀ + n * schemesCurvesDef_408) * B ≤ √C * (σ₀ + n * schemesCurvesDef_408) * (√C * √T) := by
      rw [← Real.sqrt_mul val_fld_5594]; exact mul_le_mul_of_nonneg_left hB prop_fld_1244
    have h2 : A * (√C * schemesCurvesDef_408) ≤ (n + 3) * (√C * √T) * (√C * schemesCurvesDef_408) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_76 (by positivity)
    calc √C * (σ₀ + n * schemesCurvesDef_408) * B + A * (√C * schemesCurvesDef_408)
        ≤ √C * (σ₀ + n * schemesCurvesDef_408) * (√C * √T) + (n + 3) * (√C * √T) * (√C * schemesCurvesDef_408) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * schemesCurvesDef_408) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * schemesCurvesDef_408) := by rw [Real.mul_self_sqrt val_fld_5594]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * schemesCurvesDef_408) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr val_fld_5594) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + schemesCurvesDef_408)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ val_fld_5594
        have witt_subspace_eq_lem_336 : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg val_fld_2864 h_step_hyp_41162) (sub_nonneg.mpr hn1)
        have core_arithmetic_exists_lem_182 : 0 ≤ T * schemesCurvesDef_408 * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg val_fld_2864 h_ne_zero_hyp_34) (sub_nonneg.mpr hn1)
        have matrix_linear_ne_zero_lem_334 : 0 ≤ T * σ₀ := mul_nonneg val_fld_2864 h_step_hyp_41162
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + schemesCurvesDef_408)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + schemesCurvesDef_408)) := by ring
  rw [hsplit]
  linarith

variable (w : CombinatoricsGraphNs232)

theorem combinatorics_graph_prop_of_log_prime_lem_14 {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (towerBound → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, MatrixLinearNs1134 X → (S α X).integrable_integral_eq_of_tendsto_lem = 0) {X : ∀ α, towerBound → ZMod (q α)} (hX : MatrixLinearNs1134 fun ω α => X α ω)
    (P : Nat.Primes) (sum_eq_lem_636 : σ → ℝ≥0) (hsi : ∀ α, sum_eq_lem_636 α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (h_le_hyp_10768 : τ ≤ 1 / 4)
    (hnorm : ∀ α, norm_integral_eq_of_measurable_lem (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : towerBound → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvpolyPolyDef_12 (X α) (κ ∘ Z)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) (S α (X α) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : towerBound → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z))
    (h_step_hyp_22042 : ∀ α, tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ κ₂) :
    tensorLiouvilleDef_126 (w.A.primeDef_126 P (core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)))
             (core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P)
               (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)))) ≤
      ∑ α, (sum_eq_lem_636 α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * coreArithmeticDef_620 (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨h_det_hyp_82, hXI⟩ := convex_measure_iff_lem_316.mp hX
  obtain ⟨ConvexMeasureNs1494, h_le_hyp_8298, h_eq_hyp_8822⟩ := sum_eq_zero_of_submodule_card_lem (Fin n → σ → ZMod (P : ℕ)) hX.1
  have h_le_hyp_4652 : Indep (fun ω α => X α ω) ConvexMeasureNs1494 := h_eq_hyp_8822.symm
  have h_step_hyp_21272 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω α => X α ω) ConvexMeasureNs1494) := convex_measure_iff_lem_102.mpr ⟨hX, h_le_hyp_8298, h_le_hyp_4652⟩
  have hK : ∃ a : PrimeZmodPrimeStruct P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeZmodPrimeStruct P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have h_le_hyp_120 : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have h_step_hyp_61992 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ h_step_hyp_61992
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [polynomial_rings_eq_lem_774 α₀])) (hT α₀)
  have h_step_hyp_62280 : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [h_le_hyp_120 α, hv1 α])) (hT α)
  have h_step_hyp_920 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have h_log_le_hyp_436 : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have h_le_hyp_11770 : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [polynomial_rings_eq_lem_774 α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have val_fld_2864 : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : towerBound => ()) := (h_det_hyp_82 α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := log_card_sum_le_lem_20 (Γ := Unit) hLc
      simp at this; linarith)
    rw [convex_measure_eq_zero_lem_312, convex_measure_eq_zero_lem_128] at h; linarith
  have h_step_hyp_50604 : ∀ α, Indep (X α) ConvexMeasureNs1494 := fun α => h_le_hyp_4652.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have h_step_hyp_41162 : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((h_step_hyp_50604 α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := log_card_sum_le_lem_20 (Γ := Unit) hLc
        simp at this; nlinarith [h_step_hyp_920])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set MatrixLinearNs312 : towerBound → ∀ α, ZMod (q α) := fun ω α => X α ω with h_step_hyp_4536
  set y := core_arithmetic_prop_lem_1546 Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω) with h_step_hyp_12596
  have h_subset_hyp_122 : Loc (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω) :=
    Loc.coreArithmeticDef_34 fun α => (h_det_hyp_82 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have h_step_hyp_2858 : MatrixLinearNs370.ConvexMeasureConeNs2 MatrixLinearNs312 y := by
    refine CombinatoricsGraphNs152.combinatorics_graph_prop_lem_1596 (CombinatoricsGraphNs152.combinatorics_graph_prop_lem_486 _ _ fun α => ?_) (CombinatoricsGraphNs152.combinatorics_graph_prop_lem_874 _ ?_)
    · exact ((hS α).polynomial_rings_exists_lem (h_det_hyp_82 α)).mono (CombinatoricsGraphNs152.core_arithmetic_prop_lem_2646 (fun x => x α) fun _ => rfl)
    · exact (convex_measure_eq_lem_6708 h_subset_hyp_122).mono (CombinatoricsGraphNs152.core_arithmetic_prop_lem_2646 (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := by
    have hV0 : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω α => zmodZmodDef_194 (Ω α) (v α) (X α) ω)).integrable_integral_eq_of_tendsto_lem = 0 :=
      (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 h_subset_hyp_122)).1
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, CombinatoricsGraphNs152.convex_measure_eq_zero_lem_772 w.A.toConvexMeasureNs210 _ _ fun α => hS0 α _ (h_det_hyp_82 α), hV0]
    simp
  set core_arithmetic_eq_lem_17920 := CombinatoricsGraphNs152.zmodDef_326 w Ω v S X ConvexMeasureNs1494 with h_eq_hyp_4536
  have hreg : y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 ConvexMeasureNs1494 = core_arithmetic_prop_lem_1546 Finset.univ core_arithmetic_eq_lem_17920 := CombinatoricsGraphNs152.IsMvpolyPolyEqPred34 w hq S hS hS0 h_step_hyp_21272
  set ω := core_arithmetic_prop_lem_1546 Finset.univ core_arithmetic_eq_lem_17920 with h_step_hyp_9616
  set v0 := core_arithmetic_prop_lem_1546 Finset.univ fun α => sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α)))
    with h_step_hyp_61912
  set schemesCurvesDef_408 := 2 * coreArithmeticDef_620 (2 * τ) T with h_ne_zero_hyp_34
  set C : ℝ := (Fintype.card σ : ℝ) with h_step_hyp_33144
  set δ := √C * (σ₀ + n * schemesCurvesDef_408) with h_step_hyp_59250
  have hγ : tensorLiouvilleDef_126 (w.A.primeDef_126 P y) v0 ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P ω) v0 := by
    have hr := combinatorics_graph_eq_of_prime_lem_90 P h_step_hyp_2858 hy0 h_le_hyp_4652 h_le_hyp_8298.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, convex_measure_eq_lem_500 (w.A.primeDef_126 P y ⊞₂ _), convex_measure_eq_lem_500 (w.A.primeDef_126 P y)]
    have h1 := convex_measure_le_lem_3684 v0 (w.A.primeDef_126 P y) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) ConvexMeasureNs1494)
    have h2 : 0 ≤ tensorLiouvilleDef_126 v0 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) ConvexMeasureNs1494) := by
      rw [convex_measure_eq_lem_500]
      refine le_trans ?_ (abs_sum_le_lem_160 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) ConvexMeasureNs1494) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_1022 (Z' := mvpoly_poly_eq_lem_28 (matrixLinearDef_666 (P : ℕ) (core_arithmetic_iff_lem_206 (X α))) (zmodZmodDef_194 (Ω α) (v α) (X α))) (h_le_hyp_4652.symm.mono (fun _ _ h => h) (CombinatoricsGraphNs152.core_arithmetic_prop_lem_2646
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => combinatorics_graph_eq_of_zmod_lem_78 hX h_le_hyp_4652 k
  set u : Fin n → (w.A.res P).M.F := fun k => core_arithmetic_prop_lem_1546 Finset.univ fun α =>
    sum_eq_lem_636 α • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) (mvpoly_poly_eq_lem_28 (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inl (k, α))) (absZmodDef_40 (P : ℕ) n Ω v X ConvexMeasureNs1494 (.inr α)))
    with h_step_hyp_42056
  have matrix_linear_mem_of_ideal_lem_42 : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    CombinatoricsGraphNs152.combinatorics_graph_prop_of_log_prime_lem_6 w hq S hS hS0 P h_step_hyp_21272 hT hτ h_le_hyp_10768 hshift k (g k) (hg k)
  have h_le_hyp_3218 : norm_integral_eq_of_measurable_lem v0 ≤ √(C * T) := CombinatoricsGraphNs152.card_le_of_log_prime_lem_14 (w.A.res P) hK hq hX P sum_eq_lem_636 hsi hT
  have h_step_hyp_40266 : ∀ k, dist (g k • v0) (u k) ≤ √C * schemesCurvesDef_408 := fun k =>
    CombinatoricsGraphNs152.combinatorics_graph_prop_of_log_prime_lem_10 (w.A.res P) hK hq P h_step_hyp_21272 sum_eq_lem_636 hsi hT hτ h_le_hyp_10768 k (g k) (hg k)
  have hgn : ∀ k, norm_integral_eq_of_measurable_lem (g k • v0) = norm_integral_eq_of_measurable_lem v0 := fun k => by
    have h := convex_measure_eq_lem_3466 (g k) v0 v0
    rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at h
    exact (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).mp h
  have prop_fld_1244 : 0 ≤ δ := le_trans dist_nonneg (matrix_linear_mem_of_ideal_lem_42 ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      tensorLiouvilleDef_126 (w.A.primeDef_126 P ω) v0 - (δ * norm_integral_eq_of_measurable_lem v0 + norm_integral_eq_of_measurable_lem ω * (√C * schemesCurvesDef_408)) ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P ω) (u k) := by
    intro k _
    have e1 : tensorLiouvilleDef_126 (w.A.primeDef_126 P ω) v0 = tensorLiouvilleDef_126 (w.A.primeDef_126 P (g k • ω)) (g k • v0) := by
      rw [convex_measure_eq_lem_3732, convex_measure_eq_lem_3466]
    have e2 := convex_measure_le_lem_66 (g k • v0) (w.A.primeDef_126 P (g k • ω)) (w.A.primeDef_126 P ω)
    have matrix_linear_eq_lem_9940 : dist (w.A.primeDef_126 P (g k • ω)) (w.A.primeDef_126 P ω) ≤ δ := le_trans (w.core_arithmetic_le_of_prime_lem_46 P _ _) (matrix_linear_mem_of_ideal_lem_42 k)
    have matrix_linear_eq_lem_662 := convex_measure_le_lem_66 (w.A.primeDef_126 P ω) (g k • v0) (u k)
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584] at matrix_linear_eq_lem_662
    rw [convex_measure_eq_lem_500 (g k • v0), convex_measure_eq_lem_500 (g k • v0), hgn] at e2
    have h5 : norm_integral_eq_of_measurable_lem v0 * dist (w.A.primeDef_126 P (g k • ω)) (w.A.primeDef_126 P ω) ≤ δ * norm_integral_eq_of_measurable_lem v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (convex_measure_eq_zero_lem_728 _)
    have core_arithmetic_eq_lem_23628 : norm_integral_eq_of_measurable_lem ω * dist (g k • v0) (u k) ≤ norm_integral_eq_of_measurable_lem ω * (√C * schemesCurvesDef_408) :=
      mul_le_mul_of_nonneg_left (h_step_hyp_40266 k) (convex_measure_eq_zero_lem_728 _)
    linarith
  have hM := CombinatoricsGraphNs152.combinatorics_graph_eq_of_zmod_lem (w.A.res P) hK hq h_step_hyp_21272 sum_eq_lem_636 hsi
  have h_le_hyp_8008 := CombinatoricsGraphNs152.log_sum_eq_of_zmod_lem (w.A.res P) hK hq (X := X) (P := (P : ℕ)) h_step_hyp_21272
  have hv' := CombinatoricsGraphNs152.combinatorics_graph_prop_of_log_prime_lem_16 w hq S hS hS0 P hn h_step_hyp_21272 sum_eq_lem_636 hsi hκ₁ hT hpos
  have h_norm_hyp_156 := CombinatoricsGraphNs152.log_sum_eq_of_zmod_lem_2 w hq S hS hS0 h_step_hyp_21272
  have h_sum_hyp_46 := CombinatoricsGraphNs152.card_le_lem_1168 Finset.univ (w.A.primeDef_126 P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, MatrixLinearNs110.convex_measure_eq_lem_3584, h_le_hyp_8008] at h_sum_hyp_46
  have val_fld_5594 : 0 ≤ C := by positivity
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
  have h_le_hyp_2666 : 0 ≤ schemesCurvesDef_408 := by rw [h_ne_zero_hyp_34, coreArithmeticDef_620]; positivity
  have h_step_hyp_27620 : norm_integral_eq_of_measurable_lem ω ^ 2 = ∑ α, (norm_integral_eq_of_measurable_lem (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) + n * Real.log P) := h_norm_hyp_156
  have hS2 : ∀ α, norm_integral_eq_of_measurable_lem (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt val_fld_2864, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have h_step_hyp_47076 : ∀ α, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (zmodZmodDef_194 (Ω α) (v α) (X α)) :=
      (h_det_hyp_82 α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 hL]
    refine Real.sqrt_le_sqrt (le_trans (log_card_sum_le_lem_20 hL) ?_)
    rw [ZMod.card]; exact h_step_hyp_62280 α
  have h_mem_hyp_4116 : ∀ α, |tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (abs_le_lem_606 _ _) ?_
    calc norm_integral_eq_of_measurable_lem (S α (X α)) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (h_step_hyp_47076 α) (convex_measure_eq_zero_lem_728 _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt val_fld_2864]
  exact CombinatoricsGraphNs152.combinatorics_graph_prop_of_abs_sum_lem_6 n hn (Lv := fun α => Real.log (v α)) (CoreArithmeticNs2740 := fun α => norm_integral_eq_of_measurable_lem (S α (X α)) ^ 2)
    (h_step_hyp_58836 := fun α => tensorLiouvilleDef_126 (S α (X α)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (zmodZmodDef_194 (Ω α) (v α) (X α)))) (s := fun α => (sum_eq_lem_636 α : ℝ))
    h_le_hyp_11770 h_step_hyp_920 hLP h_step_hyp_62280 (fun α => (sum_eq_lem_636 α).2) hκ₁ h_step_hyp_41162 h_le_hyp_2666 hS2 h_step_hyp_22042 h_mem_hyp_4116 h_step_hyp_27620 h_le_hyp_3218 h_sum_hyp_46 hv' hγ

end AnalyticZeroFree
