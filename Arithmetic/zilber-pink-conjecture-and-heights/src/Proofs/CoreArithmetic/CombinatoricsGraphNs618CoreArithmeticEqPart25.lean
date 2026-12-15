module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure110
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart19

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

open AnalyticZeroFree.WittSubspaceNs8 ConvexMeasureNs2196 CoreArithmeticNs3306
open scoped NNReal

section
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA artinGaloisDef_970 : ℕ → ℕ}

theorem core_arithmetic_eq_lem_11090 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.convexMeasureDef_266 L) :
    convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ =
      (convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hr := hT.submodule_exists_lem_2 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.val_fld_5168
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have h_step_hyp_61992 := core_arithmetic_le_lem_6806 hm
  have hj : g.convexMeasureDef_266 L = g.β * Real.exp (L * g.η) := rfl
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_7274 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.prop_fld_1614
  have h_step_hyp_45846 : r α * wd / (2 * k) ≤ g.convexMeasureDef_266 L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 h_deriv_hyp_20.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [convex_measure_eq_zero_lem_534 hR hT hE α a d (Or.inl hμβ),
      core_arithmetic_eq_zero_lem_188 _ (fun i _ => exp_le_lem_524 hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := core_arithmetic_exists_of_exp_lem hμβ (by rw [← hj]; exact hμ)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 L d μ =
      if d < (convexMeasureDef_330 hT α a α.isLt).card_le_lem_910 i₀ then 1 else 0 := core_arithmetic_lt_lem_30 _ hmem hi₀
  rw [core_arithmetic_lt_lem_30 _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold convexMeasureDef_110
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152, core_arithmetic_eq_zero_lem_930]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := convex_measure_eq_zero_lem_114 (m := m) h_deriv_hyp_20 hr0 hk hμs d
    have hφ : convexMeasureDef_718 g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans h_step_hyp_45846)
    rw [hW, hφ, zero_div, core_arithmetic_eq_zero_lem_328, core_arithmetic_eq_zero_lem_328, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 h_deriv_hyp_20)]
    linarith
  have htop : artinGaloisDef_970 α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (artinGaloisDef_970 α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ artinGaloisDef_970 α by omega)) g.val_fld_6058.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.prop_fld_1096
    unfold CoreArithmeticNs2422.expDef_32 at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have h_ne_zero_hyp_716 : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have val_fld_2980 := mul_le_mul_of_nonneg_left h5 h_ne_zero_hyp_716.le
    have val_fld_5760 := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [core_arithmetic_eq_lem_6814 hT α.isLt hi₀ htop]
  by_cases hd : d < convexMeasureDef_130 m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ convexMeasureDef_130 m (2 ^ h) k a := by unfold convexMeasureDef_130 artinGaloisDef_40; omega
    have core_arithmetic_exists_lem_828 : d ≠ 0 := by omega
    have hM : logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d ≤ IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := convex_measure_lt_lem_210 (core_arithmetic_le_lem_1780 hm) (core_arithmetic_le_lem_680 hm _ _)
        (div_pos hμ0 (mul_pos hr0 h_deriv_hyp_20)) hc
      have h2 : artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a) (μ / (r α * wd)) ≤
          artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        card_le_lem_1060 _ _ hy
      unfold convexMeasureDef_130 at hd
      omega
    rw [if_neg core_arithmetic_exists_lem_828, add_zero,
      core_arithmetic_eq_zero_lem_298 hA h_step_hyp_61992 ((convex_measure_le_lem_398 m k h_deriv_hyp_20 hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem exp_le_lem_174 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.convexMeasureDef_266 L < μ) :
    ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a 0 μ : ℝ) -
        ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) 0 μ : ℝ)) ^ 2 ≤
      (absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hr := hT.submodule_exists_lem_2 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.val_fld_5168
  have hti := hT.tiles α α.isLt
  have hj : g.convexMeasureDef_266 L = g.β * Real.exp (L * g.η) := rfl
  have h_step_hyp_42764 : g.β < g.convexMeasureDef_266 L := by
    have hL : (0 : ℝ) < L := by have := hT.core_arithmetic_lt_lem_774; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.val_fld_6058
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have h_step_hyp_16820 : (convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 L 0 μ = 0 :=
    core_arithmetic_eq_zero_lem_188 _ (fun i hi => core_arithmetic_prop_of_exp_lem_6 hi (by rw [← hj]; exact hμ))
  have hlo := convex_measure_le_lem_784 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ)
  have h_le_hyp_6202 := convex_measure_le_lem_784 (2 ^ h) a (logSumDef_16 m k wd (r α) μ 0 / logDef_4 (convexMeasureDef_534 m))
  have hs : (convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ 0 / logDef_4 (convexMeasureDef_534 m)) +
        absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ)) := by
    unfold convexMeasureDef_110
    rw [core_arithmetic_eq_zero_lem_930, if_pos rfl, h_step_hyp_16820, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ h_le_hyp_6202.1]
  rw [hs]
  by_cases h_ne_zero_hyp_122 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := core_arithmetic_exists_of_exp_lem (h_step_hyp_42764.trans hμ) h_ne_zero_hyp_122
    have h_eq_hyp_4546 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact core_arithmetic_prop_of_exp_lem_6 hc (by rw [← hj]; exact hμ) hmem
    have htop := core_arithmetic_le_lem_918 hR hT α.isLt h_eq_hyp_4546
    have h_lt_hyp_246 : i₀ < artinGaloisDef_970 α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < artinGaloisDef_40 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold artinGaloisDef_40
      omega
    rw [core_arithmetic_lt_lem_30 _ hmem hi₀, exp_eq_lem_42 hT α.isLt h_eq_hyp_4546 h_lt_hyp_246 htop, if_pos hpos,
      if_pos h_ne_zero_hyp_122, NNReal.coe_one]
    have e1 : absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ) ≤
        min 1 (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ 0 / logDef_4 (convexMeasureDef_534 m)) +
          absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [h_le_hyp_6202.1])
    have e2 := min_le_left (1 : ℝ) (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ 0 / logDef_4 (convexMeasureDef_534 m)) +
          absDef_2 (2 ^ h) (2 ^ h - 1 - α) (convexMeasureDef_718 g L m ℓ wd μ))
    nlinarith
  · push Not at h_ne_zero_hyp_122
    rw [core_arithmetic_eq_zero_lem_188 _ (fun i hi => core_arithmetic_prop_of_exp_lem_6 hi h_ne_zero_hyp_122), if_neg (not_le.mpr h_ne_zero_hyp_122),
      core_arithmetic_eq_zero_of_exp_lem_4 hT α.isLt h_ne_zero_hyp_122 0, zero_div, core_arithmetic_eq_zero_lem_328, zero_add, min_eq_right hlo.2]
    simp

theorem exp_le_lem_428 (hR : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g L m h ℓ wd iA artinGaloisDef_970)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.convexMeasureDef_266 L < μ) :
    ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ : ℝ) -
        ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < IsCardLtPred16 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < IsCardLtPred16 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.absDef_114 i).indicator 1 μ *
          ((if d < IsCardLtPred16 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < IsCardLtPred16 (convexMeasureDef_534 m) (IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have h_deriv_hyp_20 := hT.sqrt_lt_lem_10
  have hr := hT.submodule_exists_lem_2 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.val_fld_5168
  have hti := hT.tiles α α.isLt
  have hj : g.convexMeasureDef_266 L = g.β * Real.exp (L * g.η) := rfl
  have h_step_hyp_42764 : g.β < g.convexMeasureDef_266 L := by
    have hL : (0 : ℝ) < L := by have := hT.core_arithmetic_lt_lem_774; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.val_fld_6058
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have h_step_hyp_61992 := core_arithmetic_le_lem_6806 hm
  have hB := core_arithmetic_le_lem_1780 hm
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by omega
  have hj0 : 0 < g.convexMeasureDef_266 L := hβ.trans h_step_hyp_42764
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 h_deriv_hyp_20
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have h_step_hyp_16820 : (convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 L d μ = 0 :=
    core_arithmetic_eq_zero_lem_188 _ (fun i hi => core_arithmetic_prop_of_exp_lem_6 hi (by rw [← hj]; exact hμ))
  have hW := convex_measure_eq_lem_3390 (m := m) (k := k) h_deriv_hyp_20 hr0 hr.2 hR.prop_fld_1614 hμ.le d
  have h_le_hyp_6202 := convex_measure_le_lem_784 (2 ^ h) a (logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d / logDef_4 (convexMeasureDef_534 m))
  have hs : (convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g L m ℓ wd) (convexMeasureDef_330 hT α a α.isLt) α a d μ : ℝ) =
      absDef_2 (2 ^ h) a (logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d / logDef_4 (convexMeasureDef_534 m)) := by
    unfold convexMeasureDef_110
    rw [core_arithmetic_eq_zero_lem_930, if_neg core_arithmetic_exists_lem_828, h_step_hyp_16820, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr h_le_hyp_6202.2), Real.coe_toNNReal _ h_le_hyp_6202.1]
  rw [hs]
  by_cases h_ne_zero_hyp_122 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := core_arithmetic_exists_of_exp_lem (h_step_hyp_42764.trans hμ) h_ne_zero_hyp_122
    have h_eq_hyp_4546 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact core_arithmetic_prop_of_exp_lem_6 hc (by rw [← hj]; exact hμ) hmem
    have htop := core_arithmetic_le_lem_918 hR hT α.isLt h_eq_hyp_4546
    have h_lt_hyp_246 : i₀ < artinGaloisDef_970 α := lt_of_lt_of_le hi₀ hti.2.1
    rw [core_arithmetic_lt_lem_30 _ hmem hi₀, exp_eq_lem_42 hT α.isLt h_eq_hyp_4546 h_lt_hyp_246 htop, if_pos h_ne_zero_hyp_122, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨h_eq_hyp_4546, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (convex_measure_lt_lem_194 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have h_exp_lt_hyp_2 : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := core_arithmetic_le_lem_680 hm (2 ^ h) a
    have hc1 := core_arithmetic_le_lem_680 hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := core_arithmetic_le_lem_5728 hm (2 ^ h) a
    have coreArithmeticDef_660 := core_arithmetic_iff_lem_678 hB hc0 hy hd
    have coreArithmeticDef_482 := core_arithmetic_iff_lem_678 hB hc1 hy hd
    have coreArithmeticDef_1016 := core_arithmetic_iff_lem_678 hB hc1 hyi hd
    have h_step_hyp_17774 := core_arithmetic_iff_lem_678 hB hc1 h_exp_lt_hyp_2 hd
    have eL := core_arithmetic_iff_lem_44 (B := convexMeasureDef_534 m) (c := IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have prop_fld_1538 : logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d ≤
        logSumDef_6 (convexMeasureDef_534 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      convex_measure_le_lem_1896 _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : logSumDef_6 (convexMeasureDef_534 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d :=
      convex_measure_le_lem_1896 _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) ((a : ℕ) + 1) < logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have h_step_hyp_38272 := lt_of_lt_of_le hQ prop_fld_1538
      rw [if_pos (eL.mpr (coreArithmeticDef_1016.mpr h_step_hyp_38272)), if_pos (coreArithmeticDef_1016.mpr h_step_hyp_38272), if_pos (coreArithmeticDef_660.mpr hP), if_pos (coreArithmeticDef_482.mpr hQ),
        core_arithmetic_eq_lem_10398 hA h_step_hyp_61992 hQ.le]
      split_ifs <;> norm_num
    · have h_not_hyp_196 : ¬ IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) ((a : ℕ) + 1) <
          logSumDef_6 (convexMeasureDef_534 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt coreArithmeticDef_482.mp hQ), if_neg (mt h_step_hyp_17774.mp h_not_hyp_196)]
      by_cases h_step_hyp_38272 : IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) ((a : ℕ) + 1) <
          logSumDef_6 (convexMeasureDef_534 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (coreArithmeticDef_1016.mpr h_step_hyp_38272)), if_pos (coreArithmeticDef_1016.mpr h_step_hyp_38272)]
        by_cases hP : IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a < logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d
        · rw [if_pos (coreArithmeticDef_660.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [h_le_hyp_6202.1, h_le_hyp_6202.2]
        · rw [if_neg (mt coreArithmeticDef_660.mp hP), core_arithmetic_eq_zero_lem_298 hA h_step_hyp_61992 (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => h_step_hyp_38272 (coreArithmeticDef_1016.mp (eL.mp h'))), if_neg (mt coreArithmeticDef_1016.mp h_step_hyp_38272)]
        by_cases hP : IsAbsSumLePred4 (convexMeasureDef_534 m) (2 ^ h) a < logSumDef_6 (convexMeasureDef_534 m) (μ / (r α * wd)) d
        · rw [if_pos (coreArithmeticDef_660.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [h_le_hyp_6202.1, h_le_hyp_6202.2]
        · rw [if_neg (mt coreArithmeticDef_660.mp hP), core_arithmetic_eq_zero_lem_298 hA h_step_hyp_61992 (not_lt.mp hP)]
          simp
  · push Not at h_ne_zero_hyp_122
    rw [core_arithmetic_eq_zero_lem_188 _ (fun i hi => core_arithmetic_prop_of_exp_lem_6 hi h_ne_zero_hyp_122), if_neg (not_le.mpr h_ne_zero_hyp_122),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, core_arithmetic_eq_zero_of_exp_lem_4 hT α.isLt h_ne_zero_hyp_122 d, zero_div, core_arithmetic_eq_zero_lem_328]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (core_arithmetic_prop_of_exp_lem_6 (Finset.mem_Ico.mp hi).2 h_ne_zero_hyp_122), zero_mul]

end

end AnalyticZeroFree
