module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart23

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

private theorem convex_measure_eq_lem_4182 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_40 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = b m μ) (E : towerBound → ZMod (p ^ n)) :
    primeZmodDef_20 S n a E = primeZmodDef_20 S n b E := by
  unfold primeZmodDef_20
  congr 1
  funext m
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_320 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n a c E₁ E₂ v = zmodDef_164 S n b e E₁ E₂ v := by
  have h1 : primeZmodDef_20 S n a = primeZmodDef_20 S n b := funext (convex_measure_eq_of_zmod_lem_40 S hab)
  have h2 : primeZmodDef_20 S n c = primeZmodDef_20 S n e := funext (convex_measure_eq_of_zmod_lem_40 S hce)
  simp only [zmodDef_164, h1, h2]

private theorem convex_measure_eq_of_zmod_lem_236 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : zmodDef_164 S n (t • a) (t • c) E₁ E₂ v = t • zmodDef_164 S n a c E₁ E₂ v := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  simp only [zmodDef_164, convexMeasureDef_462]
  rw [artin_galois_mem_lem_746 S ha t hl.computable_eq_lem_10, artin_galois_mem_lem_746 S hc t hl.snd, CoreArithmeticNs3666.convex_measure_eq_lem_5054]

theorem convex_measure_prop_of_card_zmod_lem_4 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => zmodDef_164 S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • zmodDef_164 S n (a - IsCardLePred66 N.card a c) (c + IsCardLePred66 N.card a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s := by
  have hw := convex_measure_eq_of_card_zmod_lem_2 S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE IsConvexMeasureExistsPred82 hy s
  obtain ⟨h0, hAC⟩ := card_eq_zero_lem_56 (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rw [h_step_hyp_5224]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := convex_measure_prop_lem_1662 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := convex_measure_prop_lem_330 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : sumZmodZmodDef_18 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • sumZmodZmodDef_18 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ core_arithmetic_exists_lem_758, one_smul]
  have polynomialRingsDef_244 : primeSumZmodDef_8 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • primeSumZmodDef_8 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ core_arithmetic_exists_lem_758, one_smul]
  rw [eA, polynomialRingsDef_244, convex_measure_eq_of_zmod_lem_236 S (convex_measure_eq_lem_4182 hA _) (convex_measure_eq_lem_4182 hC _) hE]
  congr 1
  refine convex_measure_eq_of_zmod_lem_320 S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_4246 {a b c e t : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c)
    (he : ConvexMeasureNs1910 n e)
    (h : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    matrixMatrixDef_4 p n b b + matrixMatrixDef_4 p n e e + (matrixMatrixDef_4 p n a a + matrixMatrixDef_4 p n c c) - 2 * (matrixMatrixDef_4 p n b a + matrixMatrixDef_4 p n e c) =
      2 * matrixMatrixDef_4 p n t t := by
  simp only [matrixMatrixDef_4, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_eq_hyp_8674 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) hb i).1 (convex_measure_eq_lem_460 (p := p) hb i).1
  have h_eq_hyp_8396 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) he i).1 (convex_measure_eq_lem_460 (p := p) he i).1
  have h_eq_hyp_5594 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) ha i).1 (convex_measure_eq_lem_460 (p := p) ha i).1
  have h_eq_hyp_5648 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) hc i).1 (convex_measure_eq_lem_460 (p := p) hc i).1
  have h_mvpoly_poly_hyp_34 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) hb i).1 (convex_measure_eq_lem_460 (p := p) ha i).1
  have h_eq_hyp_1294 := core_arithmetic_le_lem_102 (convex_measure_eq_lem_460 (p := p) he i).1 (convex_measure_eq_lem_460 (p := p) hc i).1
  simp only [primeIntegralPrimeDef]
  have IsCoreArithmeticLePred400 : Integrable (fun μ => (core_arithmetic_prop_lem_2 p (b i) μ : ℝ) * core_arithmetic_prop_lem_2 p (b i) μ + (core_arithmetic_prop_lem_2 p (e i) μ : ℝ) * core_arithmetic_prop_lem_2 p (e i) μ)
      (zmodDef_38 p) := h_eq_hyp_8674.add h_eq_hyp_8396
  have polynomialRingsDef_1182 : Integrable (fun μ => (core_arithmetic_prop_lem_2 p (a i) μ : ℝ) * core_arithmetic_prop_lem_2 p (a i) μ + (core_arithmetic_prop_lem_2 p (c i) μ : ℝ) * core_arithmetic_prop_lem_2 p (c i) μ)
      (zmodDef_38 p) := h_eq_hyp_5594.add h_eq_hyp_5648
  have coreArithmeticDef_2008 : Integrable (fun μ => (core_arithmetic_prop_lem_2 p (b i) μ : ℝ) * core_arithmetic_prop_lem_2 p (a i) μ + (core_arithmetic_prop_lem_2 p (e i) μ : ℝ) * core_arithmetic_prop_lem_2 p (c i) μ)
      (zmodDef_38 p) := h_mvpoly_poly_hyp_34.add h_eq_hyp_1294
  have h_integrable_hyp_168 : Integrable (fun μ => ((core_arithmetic_prop_lem_2 p (b i) μ : ℝ) * core_arithmetic_prop_lem_2 p (b i) μ + (core_arithmetic_prop_lem_2 p (e i) μ : ℝ) * core_arithmetic_prop_lem_2 p (e i) μ) +
      ((core_arithmetic_prop_lem_2 p (a i) μ : ℝ) * core_arithmetic_prop_lem_2 p (a i) μ + (core_arithmetic_prop_lem_2 p (c i) μ : ℝ) * core_arithmetic_prop_lem_2 p (c i) μ)) (zmodDef_38 p) := IsCoreArithmeticLePred400.add polynomialRingsDef_1182
  have h_integrable_hyp_74 : Integrable (fun μ => 2 * ((core_arithmetic_prop_lem_2 p (b i) μ : ℝ) * core_arithmetic_prop_lem_2 p (a i) μ + (core_arithmetic_prop_lem_2 p (e i) μ : ℝ) * core_arithmetic_prop_lem_2 p (c i) μ))
      (zmodDef_38 p) := coreArithmeticDef_2008.const_mul 2
  rw [← integral_add h_eq_hyp_8674 h_eq_hyp_8396, ← integral_add h_eq_hyp_5594 h_eq_hyp_5648, ← integral_add IsCoreArithmeticLePred400 polynomialRingsDef_1182, ← integral_add h_mvpoly_poly_hyp_34 h_eq_hyp_1294,
    ← integral_const_mul, ← integral_sub h_integrable_hyp_168 h_integrable_hyp_74, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

theorem card_le_of_zmod_lem_12 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (zmodDef_6 p N (fun v => zmodDef_164 S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • zmodDef_164 S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * matrixMatrixDef_4 p n (IsCardLePred66 N.card a c) (IsCardLePred66 N.card a c) := by
  have IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) (fun _ : towerBound => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1
  have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using h
  have hs := convex_measure_prop_of_card_zmod_lem_4 S hW ha hc hac hk hd hE IsConvexMeasureExistsPred82 hy s
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662] at hs
  rw [hs, CoreArithmeticNs3666.convex_measure_eq_zero_lem, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_step_hyp_5224
  set t := IsCardLePred66 N.card a c with h_step_hyp_45322
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rw [h_step_hyp_5224]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := card_eq_zero_lem_56 (N := N) hW ha hc hac hk hd
  have hA := convex_measure_prop_lem_1662 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := convex_measure_prop_lem_330 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • sumZmodZmodDef_18 N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • primeSumZmodDef_8 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : ConvexMeasureNs1910 n b₁ := convex_measure_eq_lem_4182 hA _
  have hB₂ : ConvexMeasureNs1910 n b₂ := convex_measure_eq_lem_4182 hC _
  have e₁ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have val_fld_2332 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (ConvexMeasureNs1982.measurable_lt_lem_16 hW hμ)
    simp only [h_step_hyp_45322, IsCardLePred66]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := val_fld_2332 i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have h21 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [val_fld_2332 i μ hμ]
  have hca : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : zmodDef_164 S n (a - t) (c + t) E₁ E₂ s = zmodDef_164 S n b₁ b₂ E₁ E₂ s :=
    convex_measure_eq_of_zmod_lem_320 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_580 S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    convex_measure_eq_of_zmod_lem_580 S ha ha hc hc hca hca hE, convex_measure_eq_of_zmod_lem_580 S hB₁ ha hB₂ hc h21 hca hE]
  have key := convex_measure_eq_lem_4246 (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have core_arithmetic_eq_lem_1694 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_step_hyp_5224]
  rw [core_arithmetic_eq_lem_1694]
  ring_nf
  exact le_rfl

end AnalyticZeroFree.Cone
