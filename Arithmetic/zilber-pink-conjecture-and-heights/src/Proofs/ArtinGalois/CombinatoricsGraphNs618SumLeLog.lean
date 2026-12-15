module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618HostArtinGaloisEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem sum_le_of_log_card_lem {σ : Type} (s : Finset σ) {N : ℕ} (hs : s.card ≤ N) (p : σ → w.W.M.F)
    (hp0 : ∀ i ∈ s, (p i).integrable_integral_eq_of_tendsto_lem = 0) {R δ S E : ℝ} (B e : σ → ℝ) (hp : ∀ i ∈ s, w.ConvexMeasureNs14 (p i) R (B i) (e i))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) (hS : S = N * (R + 2)) (hE : E = ∑ i ∈ s, e i + 4 * N * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (∑ i ∈ s, B i + N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ∧
      dist v (core_arithmetic_prop_lem_1546 s p) ≤ E ∧ ∀ ν : w.ConvexMeasureNs,
        w.logSumDef_14 ν v ≤ ∑ i ∈ s, (B i - zmodDef_96 ν (p i)) + N * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) +
          E * w.logSumDef_12 ν := by
  classical
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h_step_hyp_4904 : 0 ≤ E - ∑ i ∈ s, e i := by rw [hE]; simp only [add_sub_cancel_left]; positivity
  let h_step_hyp_23374 : w.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun q => (w.norm_iff_lem q).convex_measure_eq_zero_lem_570⟩
  have h_lt_hyp_968 : ∀ y : w.W.M.F, w.logSumDef_14 h_step_hyp_23374 y = w.height_2 y := fun y => by simp [ConvexMeasureReductionNs.logSumDef_14, h_step_hyp_23374]
  rcases s.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · have hK : 0 ≤ (N : ℝ) * w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · simp [h0]
      · have hN : (1 : ℝ) ≤ N := by exact_mod_cast hpos
        have val_fld_3972 : R + 2 ≤ S := by rw [hS]; nlinarith
        have hl : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
        positivity
    simp only [Finset.sum_empty] at h_step_hyp_4904 ⊢
    refine ⟨0, (Ext.IsRat.mvpoly_poly_eq_lem_20 (h := w.toExt)).mono (by linarith) (by linarith), ?_, fun ν => ?_⟩
    · simp [core_arithmetic_prop_lem_1546]
      linarith
    · rw [galois_abs_exists_lem]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ E) (artin_galois_le_lem_3294 ν)
      linarith
  · have hN1 : 1 ≤ N := le_trans (Finset.card_pos.mpr coeff_ne_zero_of_val_lem) hs
    have log_le_fld_16 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have val_fld_3972 : R + 2 ≤ S := by rw [hS]; nlinarith
    have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
    have hK : 0 ≤ w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) :=
      mul_nonneg (mul_nonneg prop_fld_2202 hS0) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    have key : ∀ i ∈ s, ∃ q : w.W.M.F, w.ConvexMeasureReductionNs2 q ∧ ConvexMeasureNs1194 q δ (R + 2) ∧ w.height_2 q ≤ B i ∧
        dist q (p i) ≤ e i + 2 * δ ∧ |q.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := fun i hi => abs_le_lem_552 w (hp i hi) hδ hδ1
    choose! q hq using key
    have h_step_hyp_26984 := log_le_lem_264 w hδ hδ1 hR hS (s.toList.map q) (by simpa using hs) (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Finset.mem_toList] at hi
      exact ⟨(hq i hi).1, (hq i hi).2.1⟩)
    have hsum : ∀ f : w.W.M.F → ℝ, ((s.toList.map q).map f).sum = ∑ i ∈ s, f (q i) := fun f => by
      rw [List.map_map]
      exact Finset.sum_map_toList s _
    have hlen : (s.toList.map q).length = s.card := by simp
    have hne' : s.toList.map q ≠ [] := by simpa using coeff_ne_zero_of_val_lem.ne_empty
    have hy : (s.toList.map q).foldr (· ⊞₂ ·) 0 = core_arithmetic_prop_lem_1546 s q := rfl
    rw [hy, hlen] at h_step_hyp_26984
    obtain ⟨hfin, h_log_eq_hyp_4, h_step_hyp_18562⟩ := h_step_hyp_26984
    have h_eq_hyp_8354 : |(core_arithmetic_prop_lem_1546 s q).integrable_integral_eq_of_tendsto_lem| ≤ 2 * N * δ := by
      rw [artin_galois_eq_zero_lem_582]
      calc |∑ i ∈ s, (q i).integrable_integral_eq_of_tendsto_lem| ≤ ∑ i ∈ s, |(q i).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ s, 2 * δ := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.2
        _ = s.card * (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * N * δ := by nlinarith
    have h_diff_hyp_96 : dist (core_arithmetic_prop_lem_1546 s q) (core_arithmetic_prop_lem_1546 s p) ≤ ∑ i ∈ s, e i + 2 * s.card * δ := by
      calc dist (core_arithmetic_prop_lem_1546 s q) (core_arithmetic_prop_lem_1546 s p) ≤ ∑ i ∈ s, dist (q i) (p i) := sum_le_lem_206 s q p
        _ ≤ ∑ i ∈ s, (e i + 2 * δ) := Finset.sum_le_sum fun i hi => (hq i hi).2.2.2.1
        _ = ∑ i ∈ s, e i + 2 * s.card * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have h_step_hyp_33000 : ∀ ν : w.ConvexMeasureNs, ∀ i ∈ s,
        w.logSumDef_14 ν (q i) ≤ B i - zmodDef_96 ν (p i) + (e i + 2 * δ) * w.logSumDef_12 ν := by
      intro ν i hi
      have h1 := (abs_le.mp (abs_le_lem_2020 ν (q i) (p i))).1
      have h2 := mul_le_mul_of_nonneg_right (hq i hi).2.2.2.1 (artin_galois_le_lem_3294 ν)
      have h3 := (hq i hi).2.2.1
      rw [artin_galois_eq_lem_7050]
      linarith
    have hm := h_log_eq_hyp_4 hne'
    have hr : ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 s q) S := ConvexMeasureExactNs.mono ⟨hm.2.1, hm.2.2⟩ (by nlinarith)
    have h_step_hyp_18246 : 2 * N * δ ≤ S := by rw [hS]; nlinarith
    have h4 : (s.card : ℝ) * (w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ≤ N * (w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) :=
      mul_le_mul_of_nonneg_right hcard hK
    refine ⟨(core_arithmetic_prop_lem_1546 s q).matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 hfin hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
    · have h := h_step_hyp_18562 h_step_hyp_23374
      rw [hsum] at h
      simp only [h_lt_hyp_968] at h
      have h2 : ∑ i ∈ s, w.height_2 (q i) ≤ ∑ i ∈ s, B i := Finset.sum_le_sum fun i hi => (hq i hi).2.2.1
      nlinarith
    · calc dist (core_arithmetic_prop_lem_1546 s q).matrix_linear_eq_lem_3254 (core_arithmetic_prop_lem_1546 s p) ≤ dist (core_arithmetic_prop_lem_1546 s q).matrix_linear_eq_lem_3254 (core_arithmetic_prop_lem_1546 s q) + dist (core_arithmetic_prop_lem_1546 s q) (core_arithmetic_prop_lem_1546 s p) :=
            dist_triangle _ _ _
        _ ≤ E := by
          rw [abs_sum_mem_lem_52, hE]
          nlinarith
    · rw [artin_galois_le_lem_3676]
      have h := h_step_hyp_18562 ν
      rw [hsum] at h
      have h2 : ∑ i ∈ s, w.logSumDef_14 ν (q i) ≤
          ∑ i ∈ s, (B i - zmodDef_96 ν (p i) + (e i + 2 * δ) * w.logSumDef_12 ν) :=
        Finset.sum_le_sum fun i hi => h_step_hyp_33000 ν i hi
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
      have primeSpectrumIdealPrimeDef := artin_galois_le_lem_3294 ν
      have h3 : (∑ i ∈ s, (e i + 2 * δ)) * w.logSumDef_12 ν ≤ E * w.logSumDef_12 ν := by
        refine mul_le_mul_of_nonneg_right ?_ primeSpectrumIdealPrimeDef
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hE]
        nlinarith
      nlinarith

theorem log_le_lem_1408 {w₁ p : w.W.M.F} {R₁ B₁ R B e δ S E : ℝ} (h₁ : w.IsRat w₁ R₁ B₁) (hp0 : p.integrable_integral_eq_of_tendsto_lem = 0)
    (hp : w.ConvexMeasureNs14 p R B e) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR₁ : 1 ≤ R₁) (hR : 1 ≤ R) (hS : S = R₁ + R + 4)
    (hE : E = e + 8 * δ) :
    ∃ v : w.W.M.F, w.IsRat v (2 * S) (B₁ + B + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ∧ dist v (w₁ ⊞₂ p) ≤ E ∧
      ∀ ν : w.ConvexMeasureNs,
        w.logSumDef_14 ν v ≤ w.logSumDef_14 ν w₁ + B - zmodDef_96 ν p + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) + E * w.logSumDef_12 ν := by
  have prop_fld_2202 : 0 ≤ w.artinGaloisDef_1328 := by linarith [w.val_fld_6436.hundred]
  let h_step_hyp_23374 : w.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun q => (w.norm_iff_lem q).convex_measure_eq_zero_lem_570⟩
  have h_lt_hyp_968 : ∀ y : w.W.M.F, w.logSumDef_14 h_step_hyp_23374 y = w.height_2 y := fun y => by simp [ConvexMeasureReductionNs.logSumDef_14, h_step_hyp_23374]
  have hw₁ : w.ConvexMeasureNs14 w₁ R₁ (w.height_2 w₁) 0 := ⟨w₁, ⟨h₁.fin, h₁.mean, h₁.range, le_rfl⟩, by simp⟩
  obtain ⟨a, ha, ham, h_le_hyp_3044, matrix_det_le_of_cont_lem, h_step_hyp_42350⟩ := abs_le_lem_552 w hw₁ hδ hδ1
  obtain ⟨b, hb, artin_galois_exists_lem_376, h_step_hyp_39484, supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_61100⟩ := abs_le_lem_552 w hp hδ hδ1
  have h_sum_hyp_320 : R₁ + 2 ≤ S := by linarith
  have h_nat_deg_hyp_62 : R + 2 ≤ S := by linarith
  have hK : 0 ≤ w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) :=
    mul_nonneg (mul_nonneg prop_fld_2202 (by linarith)) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have prod_prop_lem : ∀ ν : w.ConvexMeasureNs, w.logSumDef_14 ν (a ⊞₂ b) ≤
      w.logSumDef_14 ν a + w.logSumDef_14 ν b + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) := fun ν => by
    have h := w.val_fld_6436.box a b δ S hδ (by linarith) ha hb (ConvexMeasureNs1194.mono' ham h_sum_hyp_320) (ConvexMeasureNs1194.mono' artin_galois_exists_lem_376 h_nat_deg_hyp_62) ν ∅
      (by simp)
    simp only [Finset.sum_empty, add_zero] at h
    exact h
  have h_eq_hyp_8354 : |(a ⊞₂ b).integrable_integral_eq_of_tendsto_lem| ≤ 4 * δ := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]
    calc |a.integrable_integral_eq_of_tendsto_lem + b.integrable_integral_eq_of_tendsto_lem| ≤ |a.integrable_integral_eq_of_tendsto_lem| + |b.integrable_integral_eq_of_tendsto_lem| := abs_add_le _ _
      _ ≤ 4 * δ := by linarith
  have h_le_hyp_11480 : w.height_2 w₁ ≤ B₁ := h₁.ht
  have hm := ConvexMeasureNs1194.box hδ ham artin_galois_exists_lem_376
  have hr : ConvexMeasureExactNs (a ⊞₂ b) S := ConvexMeasureExactNs.mono ⟨hm.2.1, hm.2.2⟩ (by linarith)
  refine ⟨(a ⊞₂ b).matrix_linear_eq_lem_3254, (Ext.IsRat.matrix_linear_eq_lem_3254 (w.abs_le_lem_2318 ha hb) hr).mono (by linarith) ?_, ?_, fun ν => ?_⟩
  · have h := prod_prop_lem h_step_hyp_23374
    simp only [h_lt_hyp_968] at h
    linarith
  · calc dist (a ⊞₂ b).matrix_linear_eq_lem_3254 (w₁ ⊞₂ p) ≤ dist (a ⊞₂ b).matrix_linear_eq_lem_3254 (a ⊞₂ b) + dist (a ⊞₂ b) (w₁ ⊞₂ p) :=
          dist_triangle _ _ _
      _ ≤ 4 * δ + (dist a w₁ + dist b p) := by
          rw [abs_sum_mem_lem_52]
          exact add_le_add h_eq_hyp_8354 (convex_measure_eq_lem_7224 a b w₁ p)
      _ ≤ E := by rw [hE]; linarith
  · rw [artin_galois_le_lem_3676]
    have h := prod_prop_lem ν
    have primeSpectrumIdealPrimeDef := artin_galois_le_lem_3294 ν
    have polynomial_rings_lt_lem_106 := (abs_le.mp (abs_le_lem_2020 ν a w₁)).1
    have hb1 := (abs_le.mp (abs_le_lem_2020 ν b p)).1
    have matrix_linear_eq_lem_2406 := mul_le_mul_of_nonneg_right matrix_det_le_of_cont_lem primeSpectrumIdealPrimeDef
    have hb2 := mul_le_mul_of_nonneg_right supp_coeff_le_of_mvpoly_poly_lem_80 primeSpectrumIdealPrimeDef
    have val_fld_1674 : (0 + 2 * δ + (e + 2 * δ)) * w.logSumDef_12 ν ≤ E * w.logSumDef_12 ν :=
      mul_le_mul_of_nonneg_right (by rw [hE]; linarith) primeSpectrumIdealPrimeDef
    simp only [artin_galois_eq_lem_7050] at h ⊢
    linarith

end AnalyticZeroFree.Field.Quantitative
