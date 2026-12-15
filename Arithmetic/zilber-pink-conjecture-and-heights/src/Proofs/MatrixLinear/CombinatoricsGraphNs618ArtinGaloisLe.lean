module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphEqPart3
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ArtinGaloisMatrix
import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolySum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardLe90
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

private theorem artin_galois_le_lem_3674 {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 4) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_step_hyp_61424 : 0 < X := by linarith
  have h5 : (300 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_le_hyp_13834 : 0 ≤ X ^ 5 := by positivity
  have key : 1280000 * X ^ 5 ≤ Λ := by
    have e : X ^ 10 = X ^ 5 * X ^ 5 := by ring
    nlinarith
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 4 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 4 * (64 * X) = 1280000 * X ^ 5 := by ring
  linarith

private theorem matrix_linear_le_lem_370 {X k r b L : ℝ} (hX : 1 ≤ X) (hk : 0 ≤ k) (hr : 0 ≤ r) (h_le_hyp_5810 : k * r ≤ X) (hb : b ≤ X)
    (hL : L ≤ X) : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) ≤ 20000 * X ^ 4 := by
  have ha0 : 0 ≤ k * r := mul_nonneg hk hr
  have hsq : (k * r) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ ha0 h_le_hyp_5810 2
  have h1 : (k * r) ^ 2 * L ≤ X ^ 2 * X := by
    calc (k * r) ^ 2 * L ≤ (k * r) ^ 2 * X := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ X ^ 2 * X := mul_le_mul_of_nonneg_right hsq (by linarith)
  have h2 : b + 2000 * (k * r) ^ 2 * L ≤ X + 2000 * X ^ 3 := by nlinarith
  have hY : 0 ≤ X + 2000 * X ^ 3 := by positivity
  have h3 : 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * X * (X + 2000 * X ^ 3) := by
    calc 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) ≤ 2 * (k * r) * (X + 2000 * X ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2 * X * (X + 2000 * X ^ 3) := mul_le_mul_of_nonneg_right (by linarith) hY
  have h4 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX (by norm_num)
  have e : 2 * k * r * (b + 2000 * (k * r) ^ 2 * L) = 2 * (k * r) * (b + 2000 * (k * r) ^ 2 * L) := by ring
  rw [e]
  nlinarith

private theorem matrix_linear_eq_lem_6056 {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

private theorem log_card_le_lem_90 {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

set_option maxHeartbeats 800000 in
theorem matrix_linear_prop_of_log_card_lem_10 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 h_le_hyp_13120 τ ε e e₁ R B : ℝ} (hT : 1 ≤ T)
    (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁]
    [DecidableEq σ₁] (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (h_step_hyp_1058 : 1 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120) (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    {k : ℕ} (hk : 3 ≤ k) (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (c : Fin k → ℤ) (hc : Function.Injective c) (u : ℤ) (hu : ∀ v, c v ≠ u)
    (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) (h_log_hyp_118 : Real.log (1 + |(u : ℝ)|) ≤ T)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective (fun v => (c v : ZMod P)) ∧ ∀ v, (c v : ZMod P) ≠ u)
    (D : ConvexMeasureNs2026.Data2 w.A.M k) (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {V₀ : towerBound → ℤ} {τ₀ τ' h_step_hyp_34234 : ℝ} (h_step_hyp_53970 : Loc V₀)
    (h_step_hyp_2350 : card_abs_prod_le_lem (fun ω => V₀ ω ≠ V none ω + u * V (some (.inr j)) ω) ≤ τ₀) (hτ' : 2 * τ + τ₀ ≤ τ')
    {x : w.A.M.F} (hx₀ : x.integrable_integral_eq_of_tendsto_lem = 0) (hxA : w.ConvexMeasureNs14 x R B e)
    (hx : ω.ConvexMeasureNs2124 h_step_hyp_34234 fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n),
      CombinatoricsGraphNs150 τ' E' (fun α => Option.elim α V₀ fun β => V (some β)) → dist (w.A.primeDef_126 P x) (w.ideal_mem_of_mvpoly_poly_lem P n b E') ≤ e)
    (hε : h_step_hyp_34234 + (k + 1) * ε ≤ 1 / 2) (hτ : 0 ≤ τ) (h_eq_hyp_2388 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 10 ≤ ω.Λ) :
    dist ((k : ℝ≥0)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1)).matrix_linear_eq_lem_3254) x ≤ 3 * (e₁ + e) + 2 * MatrixLinearNs540 * T / k + 10 := by
  classical
  have core_arithmetic_exists_lem_758 : 0 < k := by omega
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast core_arithmetic_exists_lem_758
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hB0 : 0 ≤ B := (w.d.convex_measure_eq_zero_lem_348 (hfin ⟨0, core_arithmetic_exists_lem_758⟩)).trans (hD _)
  have he0 : 0 ≤ e := by
    obtain ⟨y, -, hy⟩ := hxA
    exact dist_nonneg.trans hy
  have h_step_hyp_14068 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, core_arithmetic_exists_lem_758⟩)
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  set submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -(c v); 0, 1] with h_ne_zero_hyp_186
  set PolynomialRingsNs748 : ℕ := Finset.univ.sup D.R with h_le_hyp_3060
  have h_le_hyp_12032 : ∀ v, D.R v ≤ PolynomialRingsNs748 := fun v => Finset.le_sup (f := D.R) (Finset.mem_univ v)
  set nd : Fin k → OnePoint ℚ := fun v => ((c v : ℚ) : OnePoint ℚ) with hnd
  have h_inj_hyp_164 : Function.Injective nd := by
    intro a a' h
    apply hc
    exact_mod_cast OnePoint.coe_injective h
  set matrixMatrixDef_106 : OnePoint ℚ → w.A.M.F := fun s => if h : ∃ v, nd v = s then D.z h.choose else 0 with h_step_hyp_54244
  have h_step_hyp_57614 : ∀ v, matrixMatrixDef_106 (nd v) = D.z v := by
    intro v
    have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [h_step_hyp_54244, dif_pos hex]
    rw [h_inj_hyp_164 hex.choose_spec]
  have h_step_hyp_39576 : D.matrixLinearDef_38.convex_measure_eq_lem_120 ((u : ℚ), 1) = coreArithmeticDef_210 nd matrixMatrixDef_106 PolynomialRingsNs748 ((u : ℚ) : OnePoint ℚ) := by
    unfold coreArithmeticDef_210
    rw [convex_measure_eq_lem_220 D (Finset.univ.image nd) matrixMatrixDef_106 PolynomialRingsNs748 nd (by simp) (fun v => by simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, convexMeasureDef_306, hnd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
      (fun v => (h_step_hyp_57614 v).symm) h_le_hyp_12032]
    rfl
  have diff_det_eq_of_matrix_lem_6 : ∀ v, (submoduleZmodDef_2 v).det = 1 := by
    intro v
    simp [h_ne_zero_hyp_186, Matrix.det_fin_two]
  have hap : Pairwise fun v v' => submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 ≠ 0 := by
    intro v v' h_eq_hyp_9068
    simp only [h_ne_zero_hyp_186, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact h_eq_hyp_9068 (hc (by linarith))
  set Hn : ℕ := Finset.univ.sup (fun v => (c v).natAbs) + 1 with h_le_hyp_10888
  have hH : ∀ v, matrixMatrixDef_2 (submoduleZmodDef_2 v) ≤ Hn := by
    intro v
    unfold matrixMatrixDef_2
    apply Finset.sup_le
    rintro ⟨i, i'⟩ -
    have hle : (c v).natAbs ≤ Finset.univ.sup (fun v => (c v).natAbs) :=
      Finset.le_sup (f := fun v => (c v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases i' <;> simp [h_ne_zero_hyp_186, h_le_hyp_10888] <;> omega
  have hoff : ∀ v, submoduleZmodDef_2 v 0 0 * u + submoduleZmodDef_2 v 0 1 * 1 ≠ 0 := by
    intro v
    simp only [h_ne_zero_hyp_186, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    intro h
    exact hu v (by linarith)
  have h_step_hyp_22234 : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [mvpolyPolySumDef_34, h_ne_zero_hyp_186, hnd, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_step_hyp_30072 : ∀ v, w.A.ConvexMeasureReductionNs2 (matrixMatrixDef_106 (nd v)) := fun v => by rw [h_step_hyp_57614]; exact hfin v
  have h_eq_hyp_2580 : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (matrixMatrixDef_106 (nd v)) PolynomialRingsNs748 := fun v => by rw [h_step_hyp_57614]; exact (D.int v).mono (h_le_hyp_12032 v)
  obtain ⟨hFf, h_step_hyp_39358, h_eq_hyp_1120, IsSumPrimeExistsPred2, h_step_hyp_11650, h_step_hyp_21452, h_step_hyp_38424⟩ := convex_measure_prop_of_matrix_det_lem_10 w.witt_subspace_eq_of_mvpoly_poly_lem_350 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072 h_eq_hyp_2580 ((u : ℚ) : OnePoint ℚ) (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  have h_finite_hyp_38 := convex_measure_prop_of_matrix_det_lem_18 w.witt_subspace_eq_of_mvpoly_poly_lem_350 submoduleZmodDef_2 diff_det_eq_of_matrix_lem_6 hap hH (p := (u, 1))
    isCoprime_one_right (by simpa using hoff) nd h_step_hyp_22234 matrixMatrixDef_106 h_step_hyp_30072 h_eq_hyp_2580 ((u : ℚ) : OnePoint ℚ) (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
  set F := coreArithmeticDef_210 nd matrixMatrixDef_106 PolynomialRingsNs748 ((u : ℚ) : OnePoint ℚ) with h_step_hyp_33128
  rw [h_step_hyp_39576]
  have h_le_hyp_3438 : (PolynomialRingsNs748 : ℝ) ≤ R := by
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ D.R
    have e : (PolynomialRingsNs748 : ℝ) = D.R v := by rw [h_le_hyp_3060, core_arithmetic_eq_lem_15176]
    rw [e]
    exact hR v
  have h_log_le_hyp_1018 : Real.log Hn ≤ T := by
    obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, core_arithmetic_exists_lem_758⟩, Finset.mem_univ _⟩ (fun v => (c v).natAbs)
    have e : (Hn : ℝ) = 1 + |(c v : ℝ)| := by
      rw [h_le_hyp_10888, core_arithmetic_eq_lem_15176]
      push_cast
      rw [Nat.cast_natAbs, Int.cast_abs]
      ring
    rw [e]
    exact diff_on_diff_exists_lem_8 v
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by
    rw [h_le_hyp_10888]
    push_cast
    linarith only [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.univ.sup fun v => (c v).natAbs : ℕ) : ℝ))]
  set MatrixLinearNs1282 : ℝ := ((k : ℝ) + 2) * (R + B + T + 100) with h_mem_hyp_4102
  have h_eq_hyp_8132 : MatrixLinearNs1282 ^ 10 ≤ ω.Λ := hΛ
  have h_le_hyp_5574 : (0 : ℝ) ≤ PolynomialRingsNs748 := Nat.cast_nonneg _
  obtain ⟨h_le_hyp_3292, matrixLinearDef_1242, hBS, h_le_hyp_1224, h_le_hyp_2010⟩ : 300 ≤ MatrixLinearNs1282 ∧ (k : ℝ) + T + R + B + 1 ≤ MatrixLinearNs1282 ∧ (k : ℝ) * B ≤ MatrixLinearNs1282 ∧
      (k : ℝ) * PolynomialRingsNs748 ≤ MatrixLinearNs1282 ∧ 2 * R + 1 ≤ MatrixLinearNs1282 := matrix_linear_eq_lem_6056 (by exact_mod_cast hk) h_step_hyp_14068 hB0 hT h_le_hyp_3438
  have h_lt_hyp_2038 : 0 < MatrixLinearNs1282 := lt_of_lt_of_le (by norm_num) h_le_hyp_3292
  have h_sum_hyp_326 : ∑ v, w.d.D (matrixMatrixDef_106 (nd v)) ≤ k * B := by
    calc ∑ v, w.d.D (matrixMatrixDef_106 (nd v)) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => by rw [h_step_hyp_57614]; exact hD v
      _ = k * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : Real.log (2 * Hn * k * PolynomialRingsNs748) ≤ MatrixLinearNs1282 := by
    rcases Nat.eq_zero_or_pos PolynomialRingsNs748 with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_lt_hyp_2038.le
    · have h_le_hyp_9978 : (1 : ℝ) ≤ PolynomialRingsNs748 := by exact_mod_cast hpos
      have h_norm_lt_hyp_74 : (0 : ℝ) < Hn := lt_of_lt_of_le one_pos h_le_hyp_3378
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_norm_lt_hyp_74) h_le_hyp_14672).ne' (lt_of_lt_of_le one_pos h_le_hyp_9978).ne',
        Real.log_mul (mul_pos two_pos         h_norm_lt_hyp_74).ne' h_le_hyp_14672.ne', Real.log_mul two_ne_zero h_norm_lt_hyp_74.ne']
      have sqrtNormIntegralDef : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos    (show (0 : ℝ) < 2 by norm_num)
        linarith only [this]
      have abs_exists_lem_148 := Real.log_le_sub_one_of_pos h_le_hyp_14672
      have primeDef_224 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_le_hyp_9978)
      linarith only [sqrtNormIntegralDef, abs_exists_lem_148, primeDef_224, h_log_le_hyp_1018, h_le_hyp_3438, matrixLinearDef_1242, hB0]
  have h_eq_hyp_7622 : ht ((u, 1) : ℤ × ℤ) ≤ T := by
    unfold ht
    show Real.log ((max u.natAbs (1 : ℤ).natAbs : ℕ) : ℝ) ≤ T
    rw [Int.natAbs_one]
    have hm1 : (1 : ℝ) ≤ ((max u.natAbs 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h_step_hyp_34698 : ((max u.natAbs 1 : ℕ) : ℝ) ≤ 1 + |(u : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
      exact max_le (by linarith only [abs_nonneg (u : ℝ)]) (by linarith only [abs_nonneg (u : ℝ)])
    exact (Real.log_le_log (lt_of_lt_of_le one_pos hm1) h_step_hyp_34698).trans h_log_hyp_118
  have hsq : ((k : ℝ) * PolynomialRingsNs748) ^ 2 ≤ MatrixLinearNs1282 ^ 2 := pow_le_pow_left₀ (mul_nonneg h_le_hyp_14672.le h_le_hyp_5574) h_le_hyp_1224 2
  have hDF : w.d.D F ≤ 2002 * MatrixLinearNs1282 ^ 3 := by
    have h1 : ((k : ℝ) * PolynomialRingsNs748) ^ 2 * ht ((u, 1) : ℤ × ℤ) ≤ MatrixLinearNs1282 ^ 2 * MatrixLinearNs1282 :=
      (mul_le_mul_of_nonneg_left h_eq_hyp_7622 (sq_nonneg _)).trans (mul_le_mul hsq (by linarith only [matrixLinearDef_1242, schemes_curves_mem_lem_272, h_step_hyp_14068, hB0]) val_fld_2864 (sq_nonneg _))
    have h2 : ((k : ℝ) * PolynomialRingsNs748) ^ 2 * Real.log (2 * Hn * k * PolynomialRingsNs748) ≤ MatrixLinearNs1282 ^ 2 * MatrixLinearNs1282 :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hsq h_lt_hyp_2038.le)
    have h3 : MatrixLinearNs1282 ≤ MatrixLinearNs1282 ^ 3 := le_self_pow₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
    have e : MatrixLinearNs1282 ^ 2 * MatrixLinearNs1282 = MatrixLinearNs1282 ^ 3 := by ring
    linarith only [h_finite_hyp_38, h_sum_hyp_326, hBS, h1, h2, h3, e]
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h_step_hyp_12258 : |F.integrable_integral_eq_of_tendsto_lem| ≤ k * PolynomialRingsNs748 := (h_step_hyp_39358.abs_le_lem_2132 hm).2
  have hIR := IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 hFf h_step_hyp_39358
  set κ : ℝ≥0 := (k : ℝ≥0)⁻¹ with hκ
  have h_finrank_le_hyp_86 : (κ : ℝ) = (k : ℝ)⁻¹ := by rw [hκ, NNReal.coe_inv, NNReal.coe_natCast]
  have h_step_hyp_12814 : IsRat w.d (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (2002 * MatrixLinearNs1282 ^ 3) := by
    have h : IsRat w.d (κ • F.matrix_linear_eq_lem_3254) (κ * (k * PolynomialRingsNs748 + |F.integrable_integral_eq_of_tendsto_lem|)) (κ * w.d.D F) := by
      refine ⟨hIR.fin.smul κ, by rw [FilteredRingGrading.integral_le_lem_12, hIR.mean, mul_zero], hIR.range.smul κ, ?_⟩
      have h := w.d.convex_measure_eq_lem_1554 κ 0 F.matrix_linear_eq_lem_3254
      rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
      rw [h]
      exact mul_le_mul_of_nonneg_left hIR.ht κ.2
    refine h.mono ?_ ?_
    · rw [h_finrank_le_hyp_86, inv_mul_le_iff₀ h_le_hyp_14672]
      linarith only [h_step_hyp_12258]
    · rw [h_finrank_le_hyp_86]
      have h_ne_zero_hyp_1730 : 0 ≤ w.d.D F := w.d.convex_measure_eq_zero_lem_348 hFf
      have := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ schemes_curves_mem_lem_272) h_ne_zero_hyp_1730
      linarith only [this, hDF]
  have h_step_hyp_42424 : w.ConvexMeasureNs14 (κ • F.matrix_linear_eq_lem_3254) (2 * PolynomialRingsNs748) (2002 * MatrixLinearNs1282 ^ 3) 0 := ⟨_, h_step_hyp_12814, (dist_self _).le⟩
  set K : ℝ := 1 / (8 * MatrixLinearNs1282) with hK
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by positivity
  have artin_galois_eq_lem_782 : ω.ConvexMeasureNs2124 (1 / 8) fun P => IsSumPrimeExistsPred2 P < K := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem (ω := ω) IsSumPrimeExistsPred2 h_step_hyp_11650 h_ideal_norm_ideal_lt_hyp_12 (h_step_hyp_21452 ω.S)) ?_
      (fun P _ h => h)
    exact artin_galois_le_lem_3674 h_le_hyp_3292 h_eq_hyp_8132 (matrix_linear_le_lem_370 (by linarith only [h_le_hyp_3292]) h_le_hyp_14672.le h_le_hyp_5574 h_le_hyp_1224 (h_sum_hyp_326.trans hBS) hL)
  have h_eq_hyp_3524 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := ω) Finset.univ (fun _ => ε)
    (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => val_fld_5684 v)
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := ω) hx h_eq_hyp_3524) prop_fld_2334) artin_galois_eq_lem_782
  have h_step_hyp_26672 : ω.ConvexMeasureNs2124 (h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8) fun P =>
      dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P (κ • F.matrix_linear_eq_lem_3254)) ≤ e₁ + e + 2 * MatrixLinearNs540 * T / k + 1 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) core_arithmetic_eq_lem_7230 le_rfl ?_
    rintro P hP ⟨⟨⟨hxP, h_step_hyp_37070⟩, h_step_hyp_54798⟩, h_eq_hyp_7688⟩
    have h7 := ω.prop_fld_2172 P hP
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    have h_step_hyp_53932 := zmod_prop_lem_22 hE (i := none) (j := some (.inr j)) (by simp) u
      (V' := fun α => Option.elim α V₀ fun β => V (some β)) h_step_hyp_2350
      (fun α hα => by cases α with
        | none => exact absurd rfl hα
        | some β => rfl) hτ' hτ
    have hpr := combinatorics_graph_prop_of_log_prime_lem_2 w P h7 hT (hn P hP) j hcard b hb h_step_hyp_1058 val_fld_3706
      (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (prop_fld_2134 P hP)⟩) hint hk val_fld_2332
      E hE.1 c h_step_hyp_54798.1 (fun v => D.z v) (fun v => h_step_hyp_37070 v (Finset.mem_univ v) E hE) u x (hxP _ h_step_hyp_53932)
    have h_inj_hyp_216 : Function.Injective fun v => (c v : PrimeZmodPrimeStruct P) := by
      intro a a' h
      apply h_step_hyp_54798.1
      apply (algebraMap (ZMod P) (PrimeZmodPrimeStruct P)).injective
      simpa [map_intCast] using h
    set matrix_linear_eq_zero_lem_434 : Fin k → OnePoint (PrimeZmodPrimeStruct P) := fun v => ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with h_step_hyp_410
    have h_inj_hyp_312 : Function.Injective matrix_linear_eq_zero_lem_434 := fun a a' h => h_inj_hyp_216 (OnePoint.coe_injective h)
    set z' : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
      fun s => if h : ∃ v, matrix_linear_eq_zero_lem_434 v = s then w.A.primeDef_126 P (D.z h.choose) else 0 with h_step_hyp_39472
    have hz' : ∀ v, z' (matrix_linear_eq_zero_lem_434 v) = w.A.primeDef_126 P (matrixMatrixDef_106 (nd v)) := by
      intro v
      have hex : ∃ v', matrix_linear_eq_zero_lem_434 v' = matrix_linear_eq_zero_lem_434 v := ⟨v, rfl⟩
      simp only [h_step_hyp_39472, dif_pos hex]
      rw [h_inj_hyp_312 hex.choose_spec, h_step_hyp_57614]
    have h_step_hyp_58100 : Pairwise fun v v' => ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 := by
      intro v v' h_eq_hyp_9068 hdvd
      have e : submoduleZmodDef_2 v 0 0 * submoduleZmodDef_2 v' 0 1 - submoduleZmodDef_2 v 0 1 * submoduleZmodDef_2 v' 0 0 = c v - c v' := by
        simp only [h_ne_zero_hyp_186, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_eq_hyp_9068
      apply h_step_hyp_54798.1
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c v - c v') P).2 hdvd
      push_cast at h0
      exact sub_eq_zero.1 h0
    have h_not_hyp_98 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ submoduleZmodDef_2 v 0 0 * ((u, 1) : ℤ × ℤ).1 + submoduleZmodDef_2 v 0 1 * ((u, 1) : ℤ × ℤ).2 := by
      intro v hdvd
      have e : submoduleZmodDef_2 v 0 0 * ((u, 1) : ℤ × ℤ).1 + submoduleZmodDef_2 v 0 1 * ((u, 1) : ℤ × ℤ).2 = u - c v := by
        simp only [h_ne_zero_hyp_186, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
      rw [e] at hdvd
      apply h_step_hyp_54798.2 v
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (u - c v) P).2 hdvd
      push_cast at h0
      exact (sub_eq_zero.1 h0).symm
    have h_step_hyp_28474 : ∀ v, mvpolyPolySumDef_34 (submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (matrix_linear_eq_zero_lem_434 v)) = 0 := by
      intro v
      simp [mvpolyPolySumDef_34, h_ne_zero_hyp_186, h_step_hyp_410, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
    have h_eq_hyp_2798 := h_step_hyp_38424 P h_step_hyp_58100 h_not_hyp_98 matrix_linear_eq_zero_lem_434 h_step_hyp_28474 z' hz' ((u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) (by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2])
    have hint' : ∀ s ∈ Finset.univ.image matrix_linear_eq_zero_lem_434, ConvexMeasureNs2026.ConvexMeasureNs836 (z' s) PolynomialRingsNs748 := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hz']
      exact MatrixLinearNs110.convex_measure_eq_lem_2164 P (h_eq_hyp_2580 v)
    have hfz : coreArithmeticDef_210 matrix_linear_eq_zero_lem_434 z' PolynomialRingsNs748 ((u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
        IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.A.primeDef_126 P (D.z v)) u := by
      unfold coreArithmeticDef_210
      rw [← convex_measure_iff_lem_100 (P : ℕ) _ z' _ hint']
      unfold IsConvexMeasureExistsPred82
      rfl
    rw [hfz] at h_eq_hyp_2798
    have core_arithmetic_eq_lem_3242 : dist (w.A.primeDef_126 P F) (IsConvexMeasureExistsPred82 (P : ℕ) c (fun v => w.A.primeDef_126 P (D.z v)) u) ≤ 1 := by
      have h4 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 P ≤ 1 / 2 := by
        have h1 := mul_le_mul h_le_hyp_1224 h_eq_hyp_7688.le (h_step_hyp_11650 P) h_lt_hyp_2038.le
        have e : MatrixLinearNs1282 * K = 1 / 8 := by rw [hK]; field_simp
        have e2 : 4 * (k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 P = 4 * ((k : ℝ) * PolynomialRingsNs748 * IsSumPrimeExistsPred2 P) := by ring
        linarith only [h1, e, e2]
      exact log_card_le_lem_90 h_eq_hyp_2798 h4 dist_nonneg
    have h_step_hyp_40928 : dist (w.A.primeDef_126 P F) (w.A.primeDef_126 P ((k : ℝ≥0) • x)) ≤ 1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e) :=
      (dist_triangle _ _ _).trans (add_le_add core_arithmetic_eq_lem_3242 hpr)
    have h_step_hyp_37324 : mass_2 ((w.A.res P).M.Sub Unit) = 1 := by simpa using card_lt_lem_30 (ρ := Unit) (w.A.res P).mass
    have h_eq_hyp_498 : ((k : ℝ≥0) • x).matrix_linear_eq_lem_3254 = (k : ℝ≥0) • x := by
      unfold FilteredRingGrading.matrix_linear_eq_lem_3254
      rw [FilteredRingGrading.integral_le_lem_12, hx₀, mul_zero, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
    have hc1 : dist (w.A.primeDef_126 P ((k : ℝ≥0) • x)) (w.A.primeDef_126 P F).matrix_linear_eq_lem_3254 ≤ 1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e) := by
      rw [← h_eq_hyp_498, Lift.core_arithmetic_eq_zero_lem_838]
      exact (FilteredRingGrading.abs_le_lem_1176 h_step_hyp_37324 _ _).trans (by rw [dist_comm]; exact h_step_hyp_40928)
    have hxk : w.A.primeDef_126 P x = κ • w.A.primeDef_126 P ((k : ℝ≥0) • x) := by
      rw [MatrixLinearNs110.convex_measure_eq_lem_6320, smul_smul, hκ, inv_mul_cancel₀ (by exact_mod_cast core_arithmetic_exists_lem_758.ne'), one_smul]
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, Lift.core_arithmetic_eq_zero_lem_838, hxk, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_finrank_le_hyp_86]
    have h_step_hyp_40180 : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ schemes_curves_mem_lem_272
    calc (k : ℝ)⁻¹ * dist (w.A.primeDef_126 P ((k : ℝ≥0) • x)) (w.A.primeDef_126 P F).matrix_linear_eq_lem_3254
        ≤ (k : ℝ)⁻¹ * (1 + (k * e₁ + 2 * MatrixLinearNs540 * T + k * e)) := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (k : ℝ)⁻¹ + e₁ + 2 * MatrixLinearNs540 * T / k + e := by
          field_simp
          ring
      _ ≤ e₁ + e + 2 * MatrixLinearNs540 * T / k + 1 := by linarith only [h_step_hyp_40180]
  have h_le_hyp_5226 : 0 ≤ h_step_hyp_34234 := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hx
  have hε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) prop_fld_2334
  have h_step_hyp_60538 : (k : ℝ) * ε + ε ≤ 1 / 2 := by
    have e : ((k : ℝ) + 1) * ε = (k : ℝ) * ε + ε := by ring
    linarith only [hε, h_le_hyp_5226, e]
  have he₁ : 0 ≤ e₁ := by
    have hlt : ε < 1 := by nlinarith only [h_step_hyp_60538, hε0, h_le_hyp_14672]
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists (ω := ω) (val_fld_5684 ⟨0, core_arithmetic_exists_lem_758⟩) hlt
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_le_hyp_6204 : (B + 2002 * MatrixLinearNs1282 ^ 3 + 2000 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) ≤ 1 / 8 := by
    refine artin_galois_le_lem_3674 h_le_hyp_3292 h_eq_hyp_8132 ?_
    have h_le_hyp_8002 : B ≤ MatrixLinearNs1282 := by linarith only [matrixLinearDef_1242, schemes_curves_mem_lem_272, hT, h_step_hyp_14068]
    have h1 : MatrixLinearNs1282 ≤ MatrixLinearNs1282 ^ 4 := le_self_pow₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
    have h2 : MatrixLinearNs1282 ^ 2 ≤ MatrixLinearNs1282 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
    have h3 : MatrixLinearNs1282 ^ 3 ≤ MatrixLinearNs1282 ^ 4 := pow_le_pow_right₀ (by linarith only [h_le_hyp_3292]) (by norm_num)
    have e : 2000 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4)) = 16000 * MatrixLinearNs1282 ^ 2 := by field_simp; ring
    have h4 : 0 ≤ MatrixLinearNs1282 ^ 4 := by positivity
    rw [e]
    linarith only [h_le_hyp_8002, h1, h2, h3, h4]
  have hsum : ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε = k * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε' : h_step_hyp_34234 + ∑ _v ∈ (Finset.univ : Finset (Fin k)), ε + ε + 1 / 8 +
      (B + 2002 * MatrixLinearNs1282 ^ 3 + 2000 * MatrixLinearNs1282 * (2 * MatrixLinearNs1282 / (1 / 4))) / (K * ω.Λ) < 1 := by
    rw [hsum]
    linarith only [h_le_hyp_6204, h_step_hyp_60538, hε]
  have hfin := w.sqrt_le_of_card_lem (S := MatrixLinearNs1282) (K := K) (δ := 1 / 4) hxA h_step_hyp_42424 (by norm_num)
    (by linarith only [matrixLinearDef_1242, schemes_curves_mem_lem_272, hT, hB0]) (by linarith only [h_le_hyp_2010, h_le_hyp_3438]) h_ideal_norm_ideal_lt_hyp_12 ω h_step_hyp_26672 hε'
  have h_step_hyp_57098 : Real.sqrt (8 * MatrixLinearNs1282 * K) = 1 := by
    have e : 8 * MatrixLinearNs1282 * K = 1 := by rw [hK]; field_simp
    rw [e, Real.sqrt_one]
  rw [h_step_hyp_57098] at hfin
  rw [dist_comm]
  linarith only [hfin, he₁, he0]

end AnalyticZeroFree
