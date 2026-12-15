module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.CoreArithmetic.CoreArithmeticNs1262LogExpLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1262ZmodEqBij
public import Proofs.CoreArithmetic.CoreArithmeticNs1262LogLe1100
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

theorem log_exp_le_lem_94 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (MatrixLinearNs1586 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
          Le (zmodZmodDef_238 𝓔 N Q) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
            (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
          Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) e₁) →
      TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S Λ e → WittSubspaceNs42 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) R' D o →
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η) (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le IsZmodZmodEqPred20 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (e₁ + ConvexMeasureNs1482.tendstoDef sc 9)) ∧
        TensorLiouvilleNs16 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S (Λ + 2) (e + ConvexMeasureNs1482.tendstoDef sc 9) ∧
        WittSubspaceNs42 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨a₀, hA⟩ := CoreArithmeticNs1262.log_exp_le_lem_194 hH
  obtain ⟨u₀, hU⟩ := CoreArithmeticNs1262.log_exp_le_lem_64 hH
  obtain ⟨r₀, h_lt_hyp_276⟩ := CoreArithmeticNs1262.log_exp_le_lem_36 hH
  refine ⟨max a₀ (max u₀ r₀), fun ce hce LinearRecurrenceNs138 cs => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA ce (le_of_max_le_left hce) LinearRecurrenceNs138 cs
  obtain ⟨C₂, c₂, h₂⟩ := hU ce (le_of_max_le_left (le_of_max_le_right hce)) LinearRecurrenceNs138 cs
  obtain ⟨C₃, c₃, h₃⟩ := h_lt_hyp_276 ce (le_of_max_le_right (le_of_max_le_right hce)) LinearRecurrenceNs138 cs
  refine ⟨max C₁ (max C₂ C₃), max c₁ (max c₂ c₃), ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 hE U δ e₁ S Λ e R' D o H1 H2 MatrixLinearNs1458 ArtinGaloisNs2688 PolynomialRingsNs1640 ArtinGaloisNs122 CombinatoricsGraphNs170 PolynomialRingsNs128 ArtinGaloisNs328 CoreArithmeticNs1796 MatrixLinearNs268 PolynomialRingsNs970
    PolynomialRingsNs2002 MatrixLinearNs1176 ArtinGaloisNs1966 h_step_hyp_30150 h_step_hyp_14226 h_step_hyp_13644 h_step_hyp_58188
  have hx : 0 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by omega) (hS.prop_fld_194.trans hS.prime_val_lt_lem_2.inj_le_lem_42)
    have h3 : ((1 : ℕ) : ℝ) < x := Nat.lt_ceil.1 h2
    norm_num at h3
    linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.polynomial_rings_exists_lem_300.1
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.core_arithmetic_le_lem_686
  have hpre : (0 : ℝ) ≤ (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := by positivity
  have h_step_hyp_41516 : ∀ c' : ℕ, c' ≤ max c₁ (max c₂ c₃) →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c' ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    fun c' hc' => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_2814 hc') hpre) H1
  have h_step_hyp_8362 : ∀ c' : ℕ, ∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c' ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q →
      Real.log Q ≤ U →
      ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
        Le (zmodZmodDef_238 𝓔 N Q) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
          (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
    intro c' Q _ hk _ hlo mvpoly_poly_ideal_exists_lem_42 J
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
    refine h_step_hyp_30150 Q hk (le_trans H1 ?_) hlo mvpoly_poly_ideal_exists_lem_42 J
    rw [← Real.exp_log hQ]
    exact Real.exp_le_exp.2 hlo
  have hS₁ := hS.mono hx (C' := C₁) (c' := c₁) (le_max_left _ _) (le_max_left _ _)
  have hS₂ := hS.mono hx (C' := C₂) (c' := c₂) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  have h_mvpoly_poly_eq_hyp_42 := hS.mono hx (C' := C₃) (c' := c₃) ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have A := h₁ B x w sc h η ε Θ m κ kl val_fld_1420 N R hS₁ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_hyp_41516 c₁ (le_max_left _ _)) H2 MatrixLinearNs1458 ArtinGaloisNs2688 PolynomialRingsNs1640 ArtinGaloisNs122 CombinatoricsGraphNs170 PolynomialRingsNs128 ArtinGaloisNs328 CoreArithmeticNs1796 MatrixLinearNs268 PolynomialRingsNs970 PolynomialRingsNs2002 MatrixLinearNs1176 ArtinGaloisNs1966 (h_step_hyp_8362 c₁) h_step_hyp_14226 h_step_hyp_13644 h_step_hyp_58188
  have CoreArithmeticNs3786 := h₂ B x w sc h η ε Θ m κ kl val_fld_1420 N R hS₂ 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_hyp_41516 c₂ ((le_max_left _ _).trans (le_max_right _ _))) H2 MatrixLinearNs1458 ArtinGaloisNs2688 PolynomialRingsNs1640 ArtinGaloisNs122 CombinatoricsGraphNs170 PolynomialRingsNs128 ArtinGaloisNs328 CoreArithmeticNs1796 MatrixLinearNs268 PolynomialRingsNs970 PolynomialRingsNs2002 MatrixLinearNs1176 ArtinGaloisNs1966
    (h_step_hyp_8362 c₂) h_step_hyp_14226 h_step_hyp_13644 h_step_hyp_58188
  have IsMatrixLinearExistsPred124 := h₃ B x w sc h η ε Θ m κ kl val_fld_1420 N R h_mvpoly_poly_eq_hyp_42 𝓔 hE U δ e₁ S Λ e R' D o
    (h_step_hyp_41516 c₃ ((le_max_right _ _).trans (le_max_right _ _))) H2 MatrixLinearNs1458 ArtinGaloisNs2688 PolynomialRingsNs1640 ArtinGaloisNs122 CombinatoricsGraphNs170 PolynomialRingsNs128 ArtinGaloisNs328 CoreArithmeticNs1796 MatrixLinearNs268 PolynomialRingsNs970 PolynomialRingsNs2002 MatrixLinearNs1176 ArtinGaloisNs1966
    (h_step_hyp_8362 c₃) h_step_hyp_14226 h_step_hyp_13644 h_step_hyp_58188
  refine ⟨?_, CoreArithmeticNs3786, IsMatrixLinearExistsPred124.1, ?_⟩
  · intro Q _ hQ diff_on_diff_exists_lem_8 J
    refine polynomial_rings_prop_lem_1776 (A Q hQ diff_on_diff_exists_lem_8 J) ?_
    have hC : ((C₁ : ℕ) : ℝ) ≤ ((max C₁ (max C₂ C₃) : ℕ) : ℝ) := Nat.cast_le.2 (le_max_left _ _)
    have := mul_le_mul_of_nonneg_right hC PolynomialRingsNs970
    gcongr
  · refine witt_subspace_prop_lem_1006 IsMatrixLinearExistsPred124.2 ?_ ?_ le_rfl
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)
    · gcongr
      exact (le_max_right _ _).trans (le_max_right _ _)

end ArtinDedekindLSeries.Base
