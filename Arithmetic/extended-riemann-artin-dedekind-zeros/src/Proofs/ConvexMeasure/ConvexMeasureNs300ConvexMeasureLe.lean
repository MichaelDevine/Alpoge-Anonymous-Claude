module
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.CoreArithmetic.AnalyticZeroFreeSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs300

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_2916 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_prime_mem_hyp_6 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_closed_hyp_32.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (X o).1 (X o).2 := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 X hX
  have hB : MatrixLinearNs1134 fun o => (X o).1 := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with h_step_hyp_13840
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs128.card_eq_lem_632 J (e.wittSubspaceDef_454 u) (e.core_arithmetic_prop_lem_1088 u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with h_step_hyp_16492
  have he₂ : 0 < e₂ := by positivity
  have h_le_hyp_732 : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_3870 : PlacedTensorLiouville.MatrixLinearNs370.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨tensorLiouvilleDef_56, hu₂, hd₂⟩ := AnalyticZeroFree.artin_galois_prop_lem_1498 w hB.1 val_fld_5822 he₂ h_le_hyp_732 h_le_hyp_3870
  have hβ : sc.T ^ c ≤ g.β := h_step_hyp_6722.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hβ
  have h_cont_hyp_150 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ h_prime_mem_hyp_6.le (by nlinarith) c).trans hG
  have h_eq_hyp_1426 : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_cont_hyp_150
  have h_lt_hyp_200 : 0 < sc.T ^ (c₁ + 1) := by positivity
  have h_step_hyp_53286 : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ tensorLiouvilleDef_56, ?_, ?_⟩
  · have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
    have h_card_le_hyp_110 : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have norm_le_lem_480 : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [h_step_hyp_16492, div_inv_eq_mul]; ring
    have h_step_hyp_12644 : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have polyCoeffSumDef_2 : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans h_step_hyp_47444) (by linarith)
    have val_fld_3692 : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.mono (hu₁.box hu₂.range) ?_
    rw [norm_le_lem_480, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y X =
        (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (X o).1 (X o).2) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    have h_step_hyp_5718 : dist u₁ ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have artin_galois_eq_lem_7246 : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      h_step_hyp_6722.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have h_step_hyp_28952 : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have h_step_hyp_26376 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ h_prime_mem_hyp_6.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have h_lt_hyp_388 : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard artin_galois_eq_lem_7246 sc.polynomial_rings_lt_lem_40.le h_prime_mem_hyp_6.le
    rw [hsplit, h_step_hyp_28952] at h1
    rw [h_step_hyp_16492, h_step_hyp_28952] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, h_step_hyp_26376, one_mul]
    rw [h3] at h1
    have h_le_hyp_1160 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left h_step_hyp_53286 hA
    have h_le_hyp_1102 : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have matrix_linear_le_lem_662 : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA h_lt_hyp_388
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left matrix_linear_le_lem_662 this
        _ = _ := mul_one _
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs300
