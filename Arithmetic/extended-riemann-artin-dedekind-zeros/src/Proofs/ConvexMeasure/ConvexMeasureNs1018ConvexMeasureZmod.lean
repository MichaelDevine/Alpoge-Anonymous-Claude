module
public import Proofs.ConvexMeasure.ConeConvexMeasureMeasurablePart3
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegralZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs448ConvexMeasureMem
public import Proofs.ConvexMeasure.ConvexMeasureNs682MeasurableExists6
public import Proofs.ConvexMeasure.ConvexMeasurePairNsPairPrimeAbsAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1018
open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense]

theorem convex_measure_prop_of_zmod_lem_192 (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧ z v = ℓ v ⊞₂ e) (η : CurveReduction p W.M) (hfin : η.ConvexMeasureNs310)
    (h_step_hyp_15458 : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) x ≤ d) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => ℓ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) η -
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * d ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) x := by
  have h1 : ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => ℓ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) η ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) η := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    rw [Finset.sum_map, Finset.sum_map]
    simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
    refine sub_le_sub_right (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_) _
    obtain ⟨e, he, h_step_hyp_40174⟩ := hz v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_40174]
    have hb := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (ℓ v) e
    linarith [h_step_hyp_15458 e he]
  have h2 := (convex_measure_prop_of_zmod_lem_242 N z).le η hfin
  have h3 := ConvexMeasureNs1422.convex_measure_le_lem_186 η (zmodDef_324 N z) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)
  rw [convex_measure_prop_of_zmod_lem_106] at h3
  have h4 := (le_abs_self _).trans (PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 (zmodDef_6 p N z s) (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (convex_measure_eq_zero_lem_728 (zmodDef_6 p N z s))
  have core_arithmetic_eq_lem_23628 := convex_measure_eq_lem_500 (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) (zmodDef_6 p N z s)
  linarith

open ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs

variable {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_prop_of_card_zmod_lem_20 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (artinGaloisDef_1574 : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧
      z v = zmodDef_164 S n (primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v)) (absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) ≤ p) :
    ∑ v ∈ N, measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 v) -
        ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p - 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N z s) (zmodDef_164 S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_sum_le_hyp_10 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have h_card_le_hyp_178 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have h_card_lt_hyp_22 : (0 : ℝ) < N'.card := by linarith
  have h_card_le_hyp_52 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) + 1)) with h_step_hyp_59250
  have h_step_hyp_16176 := convex_measure_eq_zero_lem_728 (zmodDef_6 p N z s)
  have hδ : 0 < δ := by positivity
  have h_step_hyp_21172 : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, ConvexMeasureNs1910 n (primeAbsAbsDef n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ ha
    · exact ConvexMeasureNs794.ConvexMeasureNs1234.abs_lt_lem_156 n lo
    · exact ConvexMeasureNs794.ConvexMeasureNs1234.abs_lt_lem_156 n hi
  have h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (absPrimeAbsDef_4 σ c j) := by
    intro j
    fin_cases j
    · exact AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 σ hc
    · exact h_step_hyp_21172
    · exact h_step_hyp_21172
  have hρ : ∀ j m, Measurable (primeAbsDef_6 σ lo hi a c j m) ∧
      ∀ μ ∈ matrix_linear_eq_lem_80 p, (primeAbsDef_6 σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨measurable_le_lem_18 ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold matrix_linear_eq_lem_80 at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (polynomial_rings_lt_lem_106 m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ < a m μ →
      absPrimeAbsDef_4 σ c j m μ + primeAbsDef_6 σ lo hi a c j m μ ≤ primeAbsAbsDef n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ IsPrimeZmodLtPred4 n (fun _ => lo) m μ
      simp [IsPrimeZmodLtPred4, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ IsPrimeZmodLtPred4 n (fun _ => hi) m μ
      simp [IsPrimeZmodLtPred4, hmn]
  have h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, primeAbsDef_6 σ lo hi a c j m μ ≤ t ∧
      t ≤ primeAbsAbsDef n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, absPrimeAbsDef_4 σ c j m μ ≤ primeAbsAbsDef n σ lo hi a j m μ ∧
        primeAbsAbsDef n σ lo hi a j (m + 1) μ ≤ absPrimeAbsDef_4 σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ IsPrimeZmodLtPred4 n (fun _ => lo) (n - 1) μ
      simp [IsPrimeZmodLtPred4, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ IsPrimeZmodLtPred4 n (fun _ => hi) (n - 1) μ
      simp [IsPrimeZmodLtPred4, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, h_step_hyp_26934, -, h_step_hyp_15458, -, -, IsPolyCoeffNatDegLePred6⟩ := convex_measure_prop_of_measurable_card_lem_24 S hW h_card_le_hyp_52 ha hc hac hE hδ
    (primeAbsAbsDef n σ lo hi a) (absPrimeAbsDef_4 σ c) (primeAbsDef_6 σ lo hi a c) haJ h_step_hyp_17692 hρ h_mem_hyp_3336 h_mem_hyp_3848
  have hD := IsPolyCoeffNatDegLePred6 N Finset.disjoint_sdiff artinGaloisDef_1574 (fun v => absZmodDef_14 E₁ E₂ v) (fun v => absZmodDef_26 E₁ E₂ v)
    (fun v _ => AnalyticZeroFree.convex_measure_prop_of_zmod_lem_36 E₁ E₂ v)
  have hC := convex_measure_prop_of_zmod_lem_192 N z (fun v => zmodDef_164 S n (primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v)) (absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) E₁ E₂ v) hz
    η hfin h_step_hyp_15458 s (zmodDef_164 S n a c E₁ E₂ s) (h_step_hyp_26934 s)
  have hC' : ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => primeZmodDef_20 S n (primeAbsAbsDef n σ lo hi a
        (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) (absZmodDef_14 E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
      primeZmodDef_20 S n (absPrimeAbsDef_4 σ c (artinGaloisDef_1574 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))
        (absZmodDef_26 E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) η -
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (a - c) (a - c)) + δ) ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N z s) (zmodDef_164 S n a c E₁ E₂ s) := hC
  have polynomial_rings_eq_lem_148 : ∑ v ∈ N, (measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (matrixMatrixDef_4 p n (primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v) + absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v) m + primeAbsDef_6 σ lo hi a c (artinGaloisDef_1574 v) m))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeAbsDef_6 σ lo hi a c (artinGaloisDef_1574 v) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => sum_le_lem_234 ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp (artinGaloisDef_1574 v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at polynomial_rings_eq_lem_148
  have hG := sum_le_lem_1506 (p := p) ha hc polynomial_rings_lt_lem_106 hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ h_card_lt_hyp_22]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [h_step_hyp_59250, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * matrixMatrixDef_4 p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have det_eq_lem_132 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have h_le_hyp_13608 : √(2 * matrixMatrixDef_4 p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right det_eq_lem_132 hsn)
    have h4 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (a - c) (a - c))) ≤
        3 / 2 * (norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ h_card_lt_hyp_22]
      have h5 := mul_le_mul_of_nonneg_left h_le_hyp_13608 h_step_hyp_16176
      have core_arithmetic_eq_lem_23628 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * matrixMatrixDef_4 p n (a - c) (a - c))) * N'.card =
          norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * √(2 * matrixMatrixDef_4 p n (a - c) (a - c)) := by
        field_simp
      rw [core_arithmetic_eq_lem_23628]
      linarith
    have h7 : 3 / 2 * (norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ h_card_lt_hyp_22]
      linarith
    have h_dvd_hyp_98 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) * δ ≤ 1 / 4 := by
      rw [h_step_hyp_59250, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1018

namespace ArtinDedekindLSeries.PolynomialRingsNs34
open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

def primePrimeDef_20 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := matrixMatrixDef_4 p n a a + matrixMatrixDef_4 p n c c

def sumIntegralZmodDef_2 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p

def IsZmodPropPred10 (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧ z v = zmodDef_164 S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem convex_measure_prop_of_card_zmod_lem_10 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsZmodPropPred10 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p N z s) ≤ p) :
    N.card * σ * primePrimeDef_20 p n a c - sumIntegralZmodDef_2 p n a c - 2 ≤ tensorLiouvilleDef_126 (zmodDef_6 p N z s) (zmodDef_164 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodDef_164 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodDef_164 convexMeasureDef_462
      rw [AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, convex_measure_eq_lem_2852]
    rw [hl]
    simp [primePrimeDef_20, sumIntegralZmodDef_2, matrixMatrixDef_4]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := ConvexMeasureNs1018.convex_measure_prop_of_card_zmod_lem_20 S hW ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176) s h_step_hyp_8682
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 = σ * primePrimeDef_20 p n a c := rfl
    rw [hg] at h
    unfold sumIntegralZmodDef_2
    linarith

open Classical in
theorem convex_measure_prop_of_card_zmod_lem_38 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsZmodPropPred10 S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, ConvexMeasureNs956 e ∧
      z v₀ = zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * primePrimeDef_20 p n a c - sumIntegralZmodDef_2 p n a c + lo * mass_2 p n a - 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert (v₀ : OnePoint (ZMod p)) N) z s) (zmodDef_164 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodDef_164 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodDef_164 convexMeasureDef_462
      rw [AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, convex_measure_eq_lem_2852]
    rw [hl]
    simp [primePrimeDef_20, sumIntegralZmodDef_2, matrixMatrixDef_4, AnalyticZeroFree.Cone.mass_2]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨artinGaloisDef_1574, h_ne_hyp_74⟩ : ∃ artinGaloisDef_1574 : OnePoint (ZMod p) → Fin 3, ∀ v, artinGaloisDef_1574 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧
        z v = zmodDef_164 S n (ConvexMeasurePairNs.primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v)) (ConvexMeasurePairNs.absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) E₁ E₂ v ⊞₂ e := by
      intro v core_arithmetic_eq_lem_15176
      rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | h_card_hyp_180
      · rw [h_ne_hyp_74, if_pos rfl]
        exact hz₀
      · have coeff_ne_zero_of_val_lem : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_card_hyp_180)
        rw [h_ne_hyp_74, if_neg coeff_ne_zero_of_val_lem]
        exact hz v h_card_hyp_180
    have h := ConvexMeasureNs1018.convex_measure_prop_of_card_zmod_lem_20 S hW ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) artinGaloisDef_1574 hp' z hz' s h_step_hyp_8682
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 v) = ∑ _v ∈ N, ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_card_hyp_180 => by rw [h_ne_hyp_74, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_card_hyp_180))]
    have h0 : ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 = σ * primePrimeDef_20 p n a c := rfl
    have h1 : ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 (v₀ : OnePoint (ZMod p))) = lo * AnalyticZeroFree.Cone.mass_2 p n a := by
      rw [h_ne_hyp_74, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold sumIntegralZmodDef_2
    linarith

open Classical in
theorem convex_measure_prop_of_card_zmod_lem_8 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_step_hyp_51838 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsZmodPropPred10 S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, ConvexMeasureNs956 e ∧
      z OnePoint.infty = zmodDef_164 S n (IsPrimeZmodLtPred4 n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (h_step_hyp_8682 : 8 * √(n : ℝ) * norm_integral_eq_of_measurable_lem (zmodDef_6 p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * primePrimeDef_20 p n a c + hi * mass_2 p n c - 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert OnePoint.infty N) z s) (zmodDef_164 S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : zmodDef_164 S 0 a c E₁ E₂ s = 0 := by
      unfold zmodDef_164 convexMeasureDef_462
      rw [AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, AnalyticZeroFree.Cone.ConvexMeasureNs448.convex_measure_eq_zero_of_zmod_lem_30, convex_measure_eq_lem_2852]
    rw [hl]
    simp [primePrimeDef_20, sumIntegralZmodDef_2, matrixMatrixDef_4, AnalyticZeroFree.Cone.mass_2]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem h_step_hyp_51838
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨artinGaloisDef_1574, h_ne_hyp_74⟩ : ∃ artinGaloisDef_1574 : OnePoint (ZMod p) → Fin 3, ∀ v, artinGaloisDef_1574 v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, ConvexMeasureNs956 e ∧
        z v = zmodDef_164 S n (ConvexMeasurePairNs.primeAbsAbsDef n σ lo hi a (artinGaloisDef_1574 v)) (ConvexMeasurePairNs.absPrimeAbsDef_4 σ c (artinGaloisDef_1574 v)) E₁ E₂ v ⊞₂ e := by
      intro v core_arithmetic_eq_lem_15176
      rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | h_card_hyp_180
      · rw [h_ne_hyp_74, if_pos rfl]
        exact hzi
      · have coeff_ne_zero_of_val_lem : v ≠ OnePoint.infty := fun h => h_step_hyp_51838 (h ▸ h_card_hyp_180)
        rw [h_ne_hyp_74, if_neg coeff_ne_zero_of_val_lem]
        exact hz v h_card_hyp_180
    have h := ConvexMeasureNs1018.convex_measure_prop_of_card_zmod_lem_20 S hW ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) artinGaloisDef_1574 hp' z hz' s h_step_hyp_8682
    rw [Finset.sum_insert h_step_hyp_51838] at h
    have hs : ∑ v ∈ N, ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 v) = ∑ _v ∈ N, ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_card_hyp_180 => by rw [h_ne_hyp_74, if_neg (fun h : v = OnePoint.infty => h_step_hyp_51838 (h ▸ h_card_hyp_180))]
    have h0 : ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c 0 = σ * primePrimeDef_20 p n a c := rfl
    have h1 : ConvexMeasurePairNs.measurablePrimeAbsDef p n σ lo hi a c (artinGaloisDef_1574 OnePoint.infty) =
        hi * AnalyticZeroFree.Cone.mass_2 p n c + ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p := by
      rw [h_ne_hyp_74, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34
