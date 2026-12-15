module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure154
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart48
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ExpSumMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpLe482

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace AnalyticZeroFree

open AnalyticZeroFree.WittSubspaceNs8 AnalyticZeroFree.ConvexMeasureNs1386

def convexMeasureDef_110 {g : CoreArithmeticNs2422} {L : ℕ} (m A k : ℕ) (wd r : ℝ) (h_step_hyp_43546 : ℝ → ℝ) (t : TowerConstants g L) (α a : ℕ) :
    ℕ → ℝ → ℝ≥0 := fun d μ =>
  min 1 ((absDef_2 A a (logSumDef_16 m k wd r μ d / logDef_4 (convexMeasureDef_534 m))).toNNReal +
    convexMeasureDef_644 (fun ν => (absDef_2 A (A - 1 - α) (h_step_hyp_43546 ν)).toNNReal) d μ + t.IsSumLtPred4 L d μ)

theorem measurable_le_lem_6 (g : CoreArithmeticNs2422) (L m : ℕ) (ℓ wd : ℝ) : Measurable (convexMeasureDef_718 g L m ℓ wd) :=
  measurable_prop_lem_50 _ _ _ _ _ _

theorem convex_measure_le_lem_446 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ConvexMeasureNs466 (1 / 20) (convexMeasureDef_154 (200 * ℓ) (1 / 20)) :=
  convex_measure_eq_lem_1098 (by norm_num) (by norm_num) (by linarith)

theorem convex_measure_le_lem_3284 {m : ℕ} (hm : 2 ≤ m) :
    0 < ((m : ℝ) ^ 40)⁻¹ ∧ ((m : ℝ) ^ 40)⁻¹ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have deriv_coeff_nat_deg_le_lem_6 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
  refine ⟨by positivity, ?_⟩
  rw [show (1 / 20 : ℝ) ^ 2 / 100 = (40000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) deriv_coeff_nat_deg_le_lem_6

theorem convex_measure_le_lem_2094 {g : CoreArithmeticNs2422} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (μ : ℝ) :
    0 ≤ convexMeasureDef_718 g L m ℓ wd μ ∧ convexMeasureDef_718 g L m ℓ wd μ ≤ 1 := by
  obtain ⟨hh, hh'⟩ := convex_measure_le_lem_3284 hm
  unfold convexMeasureDef_718 convexMeasureDef_120 IsLogLtPred2
  split_ifs
  · exact Set.mem_Icc.mp (convex_measure_mem_lem_334 (convex_measure_le_lem_446 hℓ) (by norm_num) (by norm_num) hh hh' _ _ _)
  · exact ⟨le_rfl, zero_le_one⟩

theorem convex_measure_eq_zero_lem_592 {g : CoreArithmeticNs2422} {L m : ℕ} {ℓ wd : ℝ} (hm : 2 ≤ m) (hℓ : 1 ≤ ℓ) (h_deriv_hyp_20 : 0 < wd)
    {μ : ℝ} (hμ : 2 * ((m : ℝ) * wd) < μ) : convexMeasureDef_718 g L m ℓ wd μ = 0 := by
  obtain ⟨hh, -⟩ := convex_measure_le_lem_3284 hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM : 0 < (m : ℝ) * wd := mul_pos hm0 h_deriv_hyp_20
  have hμ0 : 0 < μ := by linarith
  have hb : 0 < g.convexMeasureDef_266 L / 2 := by
    unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
    have := g.val_fld_5168
    positivity
  have hP : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_lt_hyp_1540 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m) 40)
  have val_fld_2332 : Real.log (μ / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹ =
      Real.log (μ / ((m : ℝ) * wd)) * (m : ℝ) ^ 40 := by
    rw [div_inv_eq_mul, div_inv_eq_mul, Real.log_div hμ0.ne' hb.ne', Real.log_div hM.ne' hb.ne',
      Real.log_div hμ0.ne' hM.ne']
    ring
  have diff_on_diff_exists_lem_8 : Real.log 2 < Real.log (μ / ((m : ℝ) * wd)) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hM]; linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have mvpoly_poly_tot_deg_le_lem_206 := mul_lt_mul_of_pos_right (lt_trans polynomial_rings_mem_of_mvpoly_poly_lem_170 diff_on_diff_exists_lem_8) hP
  have hρ : (coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℝ) < (m : ℝ) ^ 40 / 20 + 1 := by
    unfold coreArithmeticDef_400
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / 20 / ((m : ℝ) ^ 40)⁻¹ by positivity)
    rw [div_inv_eq_mul] at this ⊢
    linarith
  unfold convexMeasureDef_718 convexMeasureDef_120 IsLogLtPred2 logDef_74
  rw [if_pos hμ0]
  refine convex_measure_eq_zero_lem_828 (convex_measure_le_lem_446 hℓ) (by norm_num) (by norm_num) hh ?_
  intro ht
  have polynomial_rings_eq_lem_2624 := (Set.mem_Ico.mp ht).2
  have hfl : ((coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹ : ℕ) : ℤ) ≤
      ⌊Real.log (μ / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
        Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹⌋ := by
    rw [Int.le_floor, val_fld_2332]
    push_cast
    linarith
  have matrix_linear_le_lem_250 := Int.le_floor_add (Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
    (Real.log (μ / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹ -
      Real.log ((m : ℝ) * wd / (g.convexMeasureDef_266 L / 2)) / ((m : ℝ) ^ 40)⁻¹)
  rw [add_sub_cancel] at matrix_linear_le_lem_250
  omega

theorem ConvexMeasureNs680.log_le_lem_520 {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) : Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) ≤ (m : ℝ) / 24 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.prop_fld_920
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.prop_fld_1016
  have h_step_hyp_868 : 1 ≤ g.expDef_32 L := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_step_hyp_868)) hR.prop_fld_2196
  have hj : 1 ≤ g.convexMeasureDef_266 L := one_le_mul_of_one_le_of_one_le hβ h_step_hyp_868
  have h_deriv_hyp_20 : 0 < wd := lt_of_lt_of_le (mul_pos (by linarith) (by positivity)) hR.prop_fld_1486
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) h_deriv_hyp_20
  have h_lt_hyp_1186 : (m : ℝ) * wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 4 * m by linarith) hM.le
    calc (m : ℝ) * wd = 1 * ((m : ℝ) * wd) := by ring
      _ ≤ 4 * m * ((m : ℝ) * wd) := this
      _ = 4 * ((m : ℝ) ^ 2 * wd) := by ring
  have h1 : Real.log ((m : ℝ) * wd / g.convexMeasureDef_266 L) ≤ Real.log (4 * ((m : ℝ) ^ 2 * wd)) :=
    Real.log_le_log (div_pos hM (by linarith)) (le_trans (div_le_self hM.le hj) h_lt_hyp_1186)
  have h2 : 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) ≤ ℓ := by
    have hp : Real.log ((4 * ((m : ℝ) ^ 2 * wd)) ^ 4) = 4 * Real.log (4 * ((m : ℝ) ^ 2 * wd)) := by
      simp [Real.log_pow]
    rw [← hp]
    exact le_trans (Real.log_le_log (by positivity) hR.prop_fld_36) hR.log_le_fld_86
  have h3 : 200 * ℓ ≤ m :=
    le_trans (le_self_pow₀ (by linarith) (by have := hR.prop_fld_1102; omega)) hR.prop_fld_428
  linarith

theorem convex_measure_eq_lem_3812 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b)
    (hc : ConvexMeasureNs1910 n c) : ConvexMeasureNs1910 n fun d μ => min 1 (a d μ + b d μ + c d μ) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => min_le_left _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · exact measurable_const.min (((ha.1 d).add (hb.1 d)).add (hc.1 d))
  · exact min_le_min_left _ (add_le_add (add_le_add (ha.2.2.1 d μ) (hb.2.2.1 d μ)) (hc.2.2.1 d μ))
  · funext μ
    simp [ha.2.2.2 d hd, hb.2.2.2 d hd, hc.2.2.2 d hd]

section
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}

theorem convex_measure_le_lem_194 (m A k : ℕ) (wd r : ℝ) (h_step_hyp_43546 : ℝ → ℝ) (t : TowerConstants g L) (α a d : ℕ) (μ : ℝ) :
    convexMeasureDef_110 m A k wd r h_step_hyp_43546 t α a d μ ≤ 1 :=
  min_le_left _ _

theorem convex_measure_prop_lem_1340 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (α a : Fin (2 ^ h)) :
    ConvexMeasureNs1910 (2 * m) (convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a) := by
  have hr := hT.submodule_exists_lem_2 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h1 := convex_measure_eq_lem_7472 hT.m_ge hT.sqrt_lt_lem_10 hr0 hT.k_pos (2 ^ h) a
  have h2' := convex_measure_eq_of_measurable_lem_118 (2 ^ h) (2 ^ h - 1 - α) (measurable_le_lem_6 g L m ℓ wd)
  have h2 : ConvexMeasureNs1910 (2 * m)
      (convexMeasureDef_644 fun μ => (absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ)).toNNReal) :=
    ⟨h2'.1, h2'.2.1, h2'.2.2.1, fun d hd => h2'.2.2.2 d (by have := hT.m_ge; omega)⟩
  have hn : (convexMeasureDef_330 hT α a α.isLt).n ≤ 2 * m := by
    rw [convex_measure_eq_lem_5272 hT α.isLt a]
    exact convex_measure_le_lem_328 hT a a.isLt
  have h3 := TowerConstants.convex_measure_lt_lem_170 (t := convexMeasureDef_330 hT α a α.isLt) L hn
  exact convex_measure_eq_lem_3812 h1 h2 h3

theorem convex_measure_eq_zero_lem_534 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ : μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) :
    convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ = 0 := by
  have hr := hT.submodule_exists_lem_2 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hT.k_pos
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have matrix_linear_eq_zero_lem_508 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hβ := g.val_fld_5168
  have h_step_hyp_868 := hR.prop_fld_1096
  have hj : g.convexMeasureDef_266 L = g.β * g.expDef_32 L := rfl
  have h_lt_hyp_1296 : 0 < g.convexMeasureDef_266 L := by
    rw [hj]
    unfold CoreArithmeticNs2422.expDef_32
    positivity
  have h_le_hyp_952 : g.convexMeasureDef_266 L ≤ wd :=
    le_trans (le_mul_of_one_le_right h_lt_hyp_1296.le (one_le_pow₀ hm1)) hR.prop_fld_1486
  have h_step_hyp_1808 : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_deriv_hyp_20.le matrix_linear_eq_zero_lem_508
  have hmm : (m : ℝ) * wd ≤ (m : ℝ) ^ 2 * wd := by
    have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (by linarith : (0 : ℝ) ≤ m) h_deriv_hyp_20.le)
    nlinarith
  have hX : logSumDef_16 m k wd (r α) μ d = 0 := by
    rcases hμ with hμ | hμ
    · apply convex_measure_eq_zero_lem_114 h_deriv_hyp_20 hr0 hT.k_pos
      rw [le_div_iff₀ (by positivity)]
      have e1 : 8 * (k : ℝ) * g.β ≤ wd := by
        calc 8 * (k : ℝ) * g.β ≤ g.β * (8 * k * (m : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_508 (by positivity : (0 : ℝ) ≤ 8 * k * g.β)
              nlinarith
          _ ≤ g.β * g.expDef_32 L := mul_le_mul_of_nonneg_left h_step_hyp_868 hβ.le
          _ ≤ wd := hj ▸ h_le_hyp_952
      have e2 := mul_le_mul_of_nonneg_right hμ (by positivity : (0 : ℝ) ≤ 2 * k)
      have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right hr.1 h_deriv_hyp_20.le
      have matrix_linear_eq_lem_662 : 0 ≤ (k : ℝ) * g.β := by positivity
      nlinarith
    · have h0 := convex_measure_le_lem_398 m k h_deriv_hyp_20 hr0 μ d
      have hw : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) ≤ m := by
        exact_mod_cast convex_measure_le_lem_4056 (by have := hT.m_ge; omega)
      rw [convex_measure_eq_zero_lem_362 ?_ d] at h0
      · exact le_antisymm h0 (convex_measure_le_lem_3060 _ _ _ _ _ _)
      · rw [le_div_iff₀ (mul_pos hr0 h_deriv_hyp_20)]
        have : (convexMeasureDef_900 (convexMeasureDef_534 m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hr.2 h_deriv_hyp_20.le) (by positivity) (by positivity)
        nlinarith
  have hY : convexMeasureDef_644 (fun ν => (absDef_2 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (convexMeasureDef_718 g L m ℓ wd ν)).toNNReal) d μ = 0 := by
    have hφ : convexMeasureDef_718 g L m ℓ wd μ = 0 := by
      rcases hμ with hμ | hμ
      · apply hE.2.2.2.2 μ
        have h3 : (3 : ℝ) ≤ g.expDef_32 L := le_trans (by nlinarith) h_step_hyp_868
        rw [hj]
        nlinarith
      · exact convex_measure_eq_zero_lem_592 (by have := hT.m_ge; omega) (by linarith [hR.prop_fld_920]) h_deriv_hyp_20 (by linarith)
    simp only [convexMeasureDef_644]
    split_ifs <;> simp [hφ, convex_measure_eq_zero_lem_556]
  have IsConvexMeasureExistsPred82 : (convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 L d μ = 0 := by
    unfold TowerConstants.IsSumLtPred4
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · apply Set.indicator_of_notMem
      intro hmem
      rcases hμ with hμ | hμ
      · exact absurd (g.convex_measure_le_lem_916 hmem) (not_lt.mpr hμ)
      · have h1 := g.exp_le_lem_540 (Finset.mem_range.mp hi) hmem
        have h2 : g.β * Real.exp (L * g.η) = g.convexMeasureDef_266 L := rfl
        linarith
    · rfl
  unfold convexMeasureDef_110
  rw [hX, hY, IsConvexMeasureExistsPred82]
  simp [convex_measure_eq_zero_lem_556]

end

end AnalyticZeroFree
