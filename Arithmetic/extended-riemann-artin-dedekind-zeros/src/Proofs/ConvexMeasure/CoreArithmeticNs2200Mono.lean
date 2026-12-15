module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem ConvexMeasureNs1330.mono {c c' : ℕ} {Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : ConvexMeasureNs1330 c' Θ sc h η M) :
    ConvexMeasureNs1330 c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.polynomial_rings_exists_lem_300.1
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := h_step_hyp_48100.trans hT
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) h_ne_zero_hyp_2010
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_ne_zero_hyp_2010
  have val_fld_5644 : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans h_ne_zero_hyp_2010
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) val_fld_5644
    rw [Real.log_exp] at h1
    exact h1.trans hE.log_le_lem_1572
  have hh : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans hE.polynomial_rings_le_lem_1844
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh val_fld_5822
  have hG : 1 ≤ sc.G := (one_le_pow₀ h_mem_hyp_2814).trans hE.prop_fld_2206
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos val_fld_2864 c) (pow_le_pow_right₀ val_fld_5822 hc)
  refine ⟨hE.polynomial_rings_exists_lem_300, ?_, hE.prop_fld_1580, ?_, ?_, hE.prop_fld_1294, ?_, hE.artin_galois_le_lem_1012, ?_, ?_, ?_, hE.prop_fld_500, hE.val_fld_6058, ?_, hE.log_le_lem_1572,
    hE.log_le_fld_64, hE.log_le_fld_74, hE.prop_fld_2004, ?_⟩
  · exact hE.tot_deg_le_lem_36.trans hinv
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hE.convex_measure_le_lem_1784
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hE.prop_fld_1558
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hE.prop_fld_2206
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.prop_fld_1010
  · exact (pow_le_pow_right₀ val_fld_5822 hc).trans hE.polynomial_rings_le_lem_1844
  · exact hE.prop_fld_1322.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.prop_fld_1654

theorem AbelianHeightsNs16.convex_measure_eq_lem_6832 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → AbelianHeightsNs136} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : AbelianHeightsNs16 w sc h η P q D R o ε) : ∃ s' : AbelianHeightsNs16 w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem ConvexMeasureNs848.mono {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : ConvexMeasureNs848 w sc h η m k₀ k₁ lo U' zc) : ConvexMeasureNs848 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem convex_measure_prop_lem_1644 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U δ) : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U' δ := by
  intro Q _ hQ diff_on_diff_exists_lem_8 J
  exact h Q hQ (fun α => ⟨(diff_on_diff_exists_lem_8 α).1, (diff_on_diff_exists_lem_8 α).2.trans hU⟩) J

theorem convex_measure_exists_lem_548 {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (h_ideal_eq_hyp_24 : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have h_eq_hyp_9722 : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast h_ideal_eq_hyp_24
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, h_eq_hyp_9722⟩
  set k := Nat.find hex with hk
  have h_step_hyp_15586 : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex h_eq_hyp_9722
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right h_step_hyp_15586 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 (by positivity)

theorem convex_measure_prop_lem_948 {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) (α : σ) :
    (convexMeasureDef_176 θ P α).ConvexMeasureSitesNs2 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [convexMeasureDef_176, h3 j k hj], fun j k coeff_ne_zero_of_val_lem => h4 j k ?_⟩
  intro h0
  apply coeff_ne_zero_of_val_lem
  simp [convexMeasureDef_176, h0]

theorem AbelianHeightsNs16.mono {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : AbelianHeightsNs16 w sc h η P q D R o ε) : ∃ s' : AbelianHeightsNs16 w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, witt_subspace_prop_lem_1006 s.rat hR hD ho, fun X hX =>
    (s.sum_ne_zero_of_abs_lem X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem convex_measure_prop_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : ConvexMeasureNs1988 w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U δ) : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p y lo U' δ' := by
  intro Q _ hQ diff_on_diff_exists_lem_8 J
  exact ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (h Q hQ (fun α => ⟨(diff_on_diff_exists_lem_8 α).1, (diff_on_diff_exists_lem_8 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem convex_measure_le_lem_1158 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [Fintype Pl] {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (val_fld_4140 : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ convexMeasureDef_124 sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold convexMeasureDef_124
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_14512 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have det_eq_lem_132 := Real.sqrt_nonneg (o₁ sc)
  have h_le_hyp_13608 := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have hm1 := mul_nonneg val_fld_4140 (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have matrix_linear_eq_zero_lem_508 := mul_nonneg (add_nonneg val_fld_4140 hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have h_eq_hyp_7168 : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_7168 (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem convex_measure_le_lem_338 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {h_step_hyp_30626 : ℝ} (h : h_step_hyp_30626 ≤ (sc.T)⁻¹) : 300 * h_step_hyp_30626 ≤ o₁ sc := by
  have val_fld_5822 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_step_hyp_48100 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := h_step_hyp_48100.trans val_fld_5822
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_ne_zero_hyp_2010
  have h_le_hyp_5694 : 1 ≤ sc.T := le_trans (by norm_num) h_ne_zero_hyp_2010
  have h_le_hyp_9054 : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans val_fld_5822
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt val_fld_2864.le, Real.sqrt_nonneg sc.T, h_le_hyp_9054]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_5694 (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]
    norm_num
  calc 300 * h_step_hyp_30626 ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 val_fld_2864.le)
    _ = o₁ sc := h2.symm
end ArtinDedekindLSeries.CoreArithmeticNs2200
