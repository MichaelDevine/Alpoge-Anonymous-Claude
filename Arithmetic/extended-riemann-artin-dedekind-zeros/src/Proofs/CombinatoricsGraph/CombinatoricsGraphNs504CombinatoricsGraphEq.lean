module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs504

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem combinatorics_graph_eq_lem_3838 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) :
    ConvexMeasureNs1988.smul a (ConvexMeasureNs1988.smul b y) = ConvexMeasureNs1988.smul (a * b) y := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  simp only [ConvexMeasureNs1988.smul, smul_smul]

theorem sqrt_le_lem_136 {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) : ConvexMeasureNs1988.smul 1 y = y := by
  apply combinatorics_graph_eq_lem_3424
  funext X
  simp only [ConvexMeasureNs1988.smul, one_smul]

theorem sqrt_prop_lem {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : ConvexMeasureNs1988 w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : MatrixLinearExpansionNs y y' e) :
    MatrixLinearExpansionNs (coreArithmeticDef_846 r y) (coreArithmeticDef_846 r y') (r * Real.sqrt (r + 1) * e) := by
  unfold coreArithmeticDef_846
  refine artin_galois_subset_lem_36 (MatrixLinearExpansionNs.tensorLiouvilleDef_10 _ (MatrixLinearExpansionNs.coreArithmeticDef_34 fun l : Fin (r + 1) => MatrixLinearExpansionNs.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem combinatorics_graph_eq_of_log_lem {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → AbelianHeightsNs136}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : AbelianHeightsNs16 w sc h η P (fun _ => q) D R o ε)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (h_step_hyp_43328 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_le_hyp_11868 : ∀ a, w.ConvexMeasureNs1206 sc Q ((P a).convex_measure_eq_lem_2594 h η))
    (J : ∀ a, w.ConvexMeasureNs1206 sc q ((P a).convex_measure_eq_lem_2594 h η)) :
    MatrixLinearExpansionNs st.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, MatrixLinearExpansionNs (st.ζ a).toConvexMeasureNs1988 (J a).toArtinGaloisNs814.toConvexMeasureNs1988 (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT h_step_hyp_43328 (J a)
    have h1 := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 hQ h_step_hyp_55370 (h_le_hyp_11868 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine convex_measure_eq_lem_3854 st.sum_ne_zero_of_abs_lem (artin_galois_subset_lem_36 (MatrixLinearExpansionNs.coreArithmeticDef_34 hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.artin_galois_le_lem_1846))]
  ring


theorem combinatorics_graph_le_of_exp_lem {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < logDef_38 η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have core_arithmetic_eq_lem_23628 : Real.log 1.8 / η ≤ (logDef_38 η : ℝ) := by
      unfold logDef_38
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (logDef_38 η : ℝ) := lt_of_lt_of_le h5 core_arithmetic_eq_lem_23628
    have h_dvd_hyp_98 : k + 1 < logDef_38 η := by exact_mod_cast h7
    omega

theorem log_prop_of_exp_lem {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h1
    · exact combinatorics_graph_le_of_exp_lem hη (hg k (by omega))
    · exact absurd rfl coeff_ne_zero_of_val_lem

theorem log_prop_lem_26 {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (IsCoreArithmeticLtPred40 r g l).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [IsCoreArithmeticLtPred40]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [IsCoreArithmeticLtPred40]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [IsCoreArithmeticLtPred40]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [IsCoreArithmeticLtPred40] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h1
    · exact combinatorics_graph_le_of_exp_lem hη (hg k (by omega))
    · exact absurd rfl coeff_ne_zero_of_val_lem

theorem exp_le_lem_402 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (h_le_hyp_8496 : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (h_mem_hyp_3216 : 1 / T ≤ τ) (h_le_hyp_5100 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (h_le_hyp_6666 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have h_le_hyp_8702 : 0 ≤ τ := le_trans (by positivity) h_mem_hyp_3216
  have h_step_hyp_26740 : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have h_log_height_hyp : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have val_fld_6406 : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [h_step_hyp_26740, h_log_height_hyp, val_fld_6406, inv_mul_le_iff₀ (by positivity)]
  have val_fld_5594 : 0 ≤ C := by linarith
  have h_eq_hyp_506 : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have h_step_hyp_62540 : C ≤ r * C := le_mul_of_one_le_left val_fld_5594 hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h_mem_hyp_3216) h1]
  have h_le_hyp_7894 : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have abs_sum_le_lem_246 : 0 ≤ v := by linarith
  have h_eq_hyp_2324 : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg h_le_hyp_8702 (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg h_le_hyp_6666 h_eq_hyp_506)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 abs_sum_le_lem_246]
  nlinarith [hx1, hx2, hx3, h_le_hyp_7894, h_eq_hyp_2324]

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs504
