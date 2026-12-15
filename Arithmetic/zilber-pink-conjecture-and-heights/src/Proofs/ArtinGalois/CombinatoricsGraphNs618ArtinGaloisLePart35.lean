module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Data2
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Data2

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (D : Data2 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_le_lem_442 : sumDef_352 sc.n D.MatrixLinearNs2022.b = D.MatrixLinearNs2022.MatrixLinearNs298 * (D.mvpolyPolyProdDef_8 + D.sumDef_106) := by
  have h_ne_zero_hyp_1368 : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := le_trans g.val_fld_5168.le D.MatrixLinearNs2022.prop_fld_398
  have hs : ∀ i, IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.b i) = D.MatrixLinearNs2022.MatrixLinearNs298 * IsPrimeSumIntegralNeZeroPred sc.n (D.MatrixLinearNs2022.a i) := by
    intro i
    simp only [IsPrimeSumIntegralNeZeroPred, ArtinGaloisNs2146.b, NNReal.coe_mul, Real.coe_toNNReal _ h_ne_zero_hyp_1368, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [sumDef_352, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [mvpolyPolyProdDef_8, sumDef_244, sumDef_106, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

theorem artin_galois_le_lem_2240 (B : WittSubspaceNs122) (hB : B.Is fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)) :
    norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hTop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W (fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)) := by
    rw [IsMvpolyPolyIdealEqZeroPred12, hB]
    rfl
  rw [hTop, convex_measure_eq_lem_5852 hB.core_arithmetic_eq_lem_236]
  refine (AnalyticZeroFree.log_card_sum_le_lem_20 hB.core_arithmetic_eq_lem_236).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_le_lem_32, w.card_le_lem_32]
  rcases Nat.eq_zero_or_pos (Fintype.card h_step_hyp_47426) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < AlgebraicNumbers (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card h_step_hyp_47426 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.MatrixLinearNs2022.val_fld_5894.2
    have h2 := (D.MatrixLinearNs2022.prop_fld_1736 (.inr ())).2
    have h3 : Real.log (Fintype.card h_step_hyp_47426) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.MatrixLinearNs2022.val_fld_4334
    linarith

theorem artin_galois_le_lem_2224 (B : WittSubspaceNs122) (hB : B.Is fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)) :
    -(D.mvpolyPolyProdDef_8 + D.sumDef_106) - D.o / (g.β * sc.T ^ 2) ≤
      tensorLiouvilleDef_126 D.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (B.mvpoly_poly_eq_lem_14 w.W))) := by
  have hβ := g.val_fld_5168
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hA : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have h_step_hyp_61836 : 0 < sc.T ^ 60 := by positivity
  have core_arithmetic_exists_lem_758 : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le h_step_hyp_61836 hk
  have hneg := D.cur.neg B (D.artin_galois_le_lem_2240 B hB)
  have hip := (w.res p).sum_le_lem_1418 D.cur.D D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal (B.mvpoly_poly_eq_lem_14 w.W)
  rw [Real.coe_toNNReal _ h_ne_zero_hyp_1368.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos core_arithmetic_exists_lem_758 h_ne_zero_hyp_1368)]
  refine le_trans ?_ hneg
  rw [D.artin_galois_le_lem_442]
  have h_sum_hyp_8 : D.cur.err ≤ D.o * (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have h_le_hyp_10858 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.core_arithmetic_le_lem_4212
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left h_le_hyp_10858 hb2.le
        have core_arithmetic_eq_lem_23628 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by gcongr
  have h_mem_hyp_3552 : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_sum_hyp_8 h_mem_hyp_3552.le
  have matrix_linear_eq_lem_9940 : (-(D.mvpolyPolyProdDef_8 + D.sumDef_106) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) =
      -(D.cur.k * (D.MatrixLinearNs2022.MatrixLinearNs298 * (D.mvpolyPolyProdDef_8 + D.sumDef_106))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
    ring
  rw [matrix_linear_eq_lem_9940]
  linarith

end Data2

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs650
