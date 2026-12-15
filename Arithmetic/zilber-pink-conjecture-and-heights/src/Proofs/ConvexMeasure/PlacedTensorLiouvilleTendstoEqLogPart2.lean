module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumConvexMeasureLePart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)
  {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (𝔘 : CoreArithmeticExtendNs4.TensorLiouvilleNs12 σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_eq_of_log_lem (hl : MatrixLinearNs364 σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.ConvexMeasureReductionNs2 (y J) ∧ A.ConvexMeasureReductionNs2 (z J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y J) (r' J) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logAbsSumDef_2 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) ((norm_iff_lem R 𝔘).nu_2 (ξ • IsSubmoduleIffPred 𝔘 lam z)))) := by
  have hz : A.TensorLiouvilleNs118 lam c z := convex_measure_prop_lem_1482 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := convex_measure_eq_of_tendsto_log_lem R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have core_arithmetic_eq_lem_15176 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l) = (ξ • IsSubmoduleIffPred 𝔘 lam z).integrable_integral_eq_of_tendsto_lem := by
    rw [hU]
    exact (norm_iff_lem R 𝔘).convex_measure_eq_lem_324 _
  have hn : ((norm_iff_lem R 𝔘).nu_2 (ξ • IsSubmoduleIffPred 𝔘 lam z)).pt.1 =
      R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l) := by
    rw [core_arithmetic_eq_lem_15176, hU]
    exact (norm_iff_lem R 𝔘).convex_measure_eq_lem_2114 _
  refine (tendsto_sum_mem_lem_10 R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (core_arithmetic_eq_lem_15176 ▸ tendsto_log_abs_eq_lem_4 𝔘 hl hz hx)).congr fun J => ?_
  rw [ConvexMeasureNs62.logAbsSumDef_2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem card_sum_le_of_matrix_lem_2 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.ConvexMeasureNs104 S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.matrixDef_590 S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.matrixDef_590 S₀ t (z.step i) -
        d.logPrimeSumDef_4 y z - 24 * coreArithmeticDef_2634 r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.matrixDef_590 S₀ t ((y ⊞₂ z).step i) := by
  have key := d.IsInjProdExistsPred one_pos (by exact_mod_cast hr) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy)
    (convex_measure_iff_lem_166.2 hz)
    (fun U => d.matrixDef_590 S₀ t U + d.deg U) (by simp [d.convex_measure_eq_zero_lem_276 h₀, d.matrix_linear_eq_zero_lem_1686]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.log_prime_le_of_sum_lem_2 h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [ConvexMeasureNs62.logPrimeSumDef_4, ConvexMeasureNs62.D, coreArithmeticDef_2634, hy.sum_integral_mem_lem_10 (fun U => d.deg U) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem,
    hz.sum_integral_mem_lem_10 (fun U => d.deg U) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem,
    (hy.convex_measure_eq_lem_6082 hz).sum_integral_mem_lem_10 (fun U => d.deg U) d.matrix_linear_eq_zero_lem_1686 d.matrix_log_prime_eq_zero_lem]
  linarith
theorem convex_measure_le_lem_2612 (hl : MatrixLinearNs364 σ lam) (hc : 1 ≤ c) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logPrimeSumDef_4 (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points_2 R) (h0 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0) :
    (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n + (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam z) n - κ ≤
      (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have core_arithmetic_eq_lem_15176 : R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l) = 0 := hnl ▸ h0
  have matrix_linear_exists_lem_288 : n.pt.1 = R.C.tensorPower (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l)) (R.U l) := by
    rw [core_arithmetic_eq_lem_15176, Closed2.convex_measure_mem_lem_46 (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.TensorLiouvilleNs118 lam k w) => tendsto_sum_mem_lem_6 R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n matrix_linear_exists_lem_288
  have h_eq_hyp_9040 := L (hy.box hz)
  rw [convex_measure_eq_lem_6310 𝔘 hl hy hz] at h_eq_hyp_9040
  have hm : Tendsto (fun J => 24 * coreArithmeticDef_2634 (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((ConvexMeasureNs1342.ConvexMeasureNs70.sum_mem_lem_8 hl.le c).add l.rank).tendsto_abs_eventually_lem (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.matrix_linear_ne_zero_lem_18] with J matrix_eq_zero_lem_168
    have := mul_le_mul (mono_abs_le_lem_30 (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (combinatorics_graph_le_lem_294 _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 matrix_eq_zero_lem_168
    have g := combinatorics_graph_le_lem_294 (c * lam J)
    have matrixLinearDef_936 := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (matrixLinearDef_936.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [core_arithmetic_eq_lem_15176, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [core_arithmetic_eq_lem_15176, zero_mul, mul_zero, sub_zero] using h_eq_hyp_9040) ?_
  filter_upwards [h, hf.convex_measure_eventually_lem_134, hl.matrix_linear_ne_zero_lem_18, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 top ne hu
  have box := card_sum_le_of_matrix_lem_2 (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem convex_measure_le_lem_172 (hl : MatrixLinearNs364 σ lam) (hy : A.TensorLiouvilleNs118 lam c y) (hz : A.TensorLiouvilleNs118 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.logPrimeSumDef_4 (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (norm_iff_lem R 𝔘).B) (h0 : (norm_iff_lem R 𝔘).convex_measure_eq_lem_7024 n = 0) :
    (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y) n + (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam z) n - κ ≤
      (norm_iff_lem R 𝔘).b (IsSubmoduleIffPred 𝔘 lam y ⊞₂ IsSubmoduleIffPred 𝔘 lam z) n := by
  have mvpolyPolyDef_574 : ∀ w : FilteredRingGrading 𝔏, ContinuousWithinAt (fun n => (norm_iff_lem R 𝔘).b w n)
      {x ∈ points_2 R | R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (norm_iff_lem R 𝔘).convex_measure_eq_lem_7024 x = 0}) fun a ha a' ha' => by
      simpa only [(norm_iff_lem R 𝔘).convex_measure_eq_lem_1024, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((norm_iff_lem R 𝔘).abs_eq_zero_lem_218 w (((0 : ℝ≥0) • w).convex_measure_eq_lem_126 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (abs_eq_zero_lem_294 R hn h0)
    (((mvpolyPolyDef_574 _).add (mvpolyPolyDef_574 _)).sub continuousWithinAt_const) (mvpolyPolyDef_574 _) fun p hp =>
      convex_measure_le_lem_2612 R 𝔘 hl (Nat.le_add_left 1 c) (hy.core_arithmetic_le_lem_78 c.le_succ) (hz.core_arithmetic_le_lem_78 c.le_succ) h hp.1
        hp.2
end ConvexMeasureNs644
end PlacedTensorLiouville
