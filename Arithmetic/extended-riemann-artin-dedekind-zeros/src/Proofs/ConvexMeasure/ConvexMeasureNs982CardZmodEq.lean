module

public import Proofs.ConvexMeasure.ConvexMeasureNs188PrimeZmod50
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs472MeasurableAbsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs982

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

open Classical in
theorem card_zmod_eq_lem_24 (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl artin_galois_exists_lem_838 h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact artin_galois_exists_lem_838 h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem polynomial_rings_mem_lem_542 {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have matrix_linear_exists_lem_1318 : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have core_arithmetic_eq_lem_1284 : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold ArtinDedekindLSeries.ConvexMeasureNs188.rho
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1284) hr0, mul_nonneg matrix_linear_exists_lem_1318 (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_1284) hr0, mul_nonneg matrix_linear_exists_lem_1318 matrix_linear_eq_zero_lem_1390]

theorem convex_measure_prop_lem_482 {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b)
    (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (MatrixLinearNs1982 : AbsAbsStruct r)
    (h_step_hyp_8816 : ∀ i j μ, MatrixLinearNs1982 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b j μ) :
    IsConvexMeasureEqPred56 n ((3 * a) • MatrixLinearNs1982) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal := by
    fun_prop
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (MatrixLinearNs2072 + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • MatrixLinearNs1982) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b m μ) := by
      funext μ; simp [h_step_hyp_8816]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, h_le_hyp_15306⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := polynomial_rings_mem_lem_542 ha hμ1 h_le_hyp_15306 i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_8816]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [h_step_hyp_8816, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem convex_measure_eq_lem_5958 (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (MatrixLinearNs1982 : AbsAbsStruct r)
    (h_step_hyp_8816 : ∀ i j μ, MatrixLinearNs1982 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * rho r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • MatrixLinearNs1982) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := card_zmod_eq_lem_24 hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := AnalyticZeroFree.Cone.ConvexMeasureNs472.sum_le_of_zmod_lem_42 (N := N) (fun _ => a • b) j μ
    have hg : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [h_step_hyp_8816, h0]
    ring
  · obtain ⟨-, hμ1, h_le_hyp_15306⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h_le_hyp_15306; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have coreArithmeticDef_2274 : AnalyticZeroFree.ConvexMeasureNs60.sumZmodZmodDef_14 N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold AnalyticZeroFree.ConvexMeasureNs60.sumZmodZmodDef_14
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < AnalyticZeroFree.ConvexMeasureNs60.sumZmodZmodDef_14 N (fun _ => a / μ.toNNReal) := by
      rw [coreArithmeticDef_2274, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => a • b) j μ = μ.toNNReal * zmodZmodDef_106 N (fun _ => a / μ.toNNReal) := by
      simp only [AnalyticZeroFree.Cone.zmodZmodDef_270, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (AnalyticZeroFree.ConvexMeasureNs60.core_arithmetic_eq_lem_9970 N _ hpos).1, coreArithmeticDef_2274]
      field_simp
    obtain ⟨hx0, -⟩ := polynomial_rings_mem_lem_542 ha hμ1 h_le_hyp_15306 i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, h_step_hyp_8816, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem sum_mem_of_zmod_lem_34 (S : WittSubspaceNs1120 D) {n r : ℕ} (hp : 3 < p) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) (hc : AnalyticZeroFree.ConvexMeasureNs1910 n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ matrix_linear_eq_lem_80 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (MatrixLinearNs1982 : AbsAbsStruct r)
    (h_step_hyp_8816 : ∀ i j μ, MatrixLinearNs1982 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, primeZmodDef_44 p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982) Z s) ^ 2 := by
  have hT : IsConvexMeasureEqPred56 n ((3 * a) • MatrixLinearNs1982) := convex_measure_prop_lem_482 ha hb hc hb01 hbs MatrixLinearNs1982 h_step_hyp_8816
  have hip := convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 (some s)
  have hx : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n ((3 * a) • MatrixLinearNs1982) Z (some s)) (IsAbsZmodPropPred8 S n ((3 * a) • MatrixLinearNs1982) Z (some s)) =
      norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n ((3 * a) • MatrixLinearNs1982) Z s) ^ 2 := by
    simp [tensorLiouvilleDef_126, IsAbsZmodPropPred8]
  rw [← hx, hip, primeSumPrimeDef]
  simp only [AnalyticZeroFree.Cone.matrixMatrixDef_4, AnalyticZeroFree.Cone.ConvexMeasureNs472.integral_exists_lem]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun AnalyticZeroFree.Cone.ConvexMeasureNs472.measurable_abs_le_lem fun μ _ => ?_
    exact convex_measure_eq_lem_5958 hp ha hb01 hbs MatrixLinearNs1982 h_step_hyp_8816 j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine AnalyticZeroFree.Cone.ConvexMeasureNs472.integrable_eq_lem_52
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs982
