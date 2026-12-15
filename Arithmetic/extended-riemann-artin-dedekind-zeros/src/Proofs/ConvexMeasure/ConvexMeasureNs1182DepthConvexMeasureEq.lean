module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart5
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs160ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1228LogLe1390
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.MatrixLinear.MatrixLinearNs2680PrimeZmod6
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1182

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

section Depth

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

private theorem convex_measure_eq_lem_5034 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, h_exists_hyp_268, witt_subspace_eq_zero_lem_174⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_exists_hyp_268 m μ) t.2
  · rw [Pi.smul_apply, witt_subspace_eq_zero_lem_174 m hm, _root_.smul_zero]

private theorem convex_measure_eq_lem_2198 (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    matrixMatrixDef_4 p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * matrixMatrixDef_4 p n a a := by
  simp only [matrixMatrixDef_4, Finset.mul_sum, primeIntegralPrimeDef]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem convex_measure_eq_lem_5244 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    primePrimeDef_20 p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * primePrimeDef_20 p n a c := by
  simp only [primePrimeDef_20, convex_measure_eq_lem_2198, mul_add]

private theorem convex_measure_eq_lem_5366 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    sumIntegralZmodDef_2 p n (σ • a) (σ • c) = (σ : ℝ) * sumIntegralZmodDef_2 p n a c := by
  simp only [sumIntegralZmodDef_2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem convex_measure_eq_lem_900 {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 m a)
    (hc : ConvexMeasureNs1910 m c) (k : ℕ) :
    matrixMatrixDef_4 p n (IsCardLePred66 k a c) (IsCardLePred66 k a c) = matrixMatrixDef_4 p m (IsCardLePred66 k a c) (IsCardLePred66 k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, deriv_card_coeff_prop_lem⟩ := hc
  unfold matrixMatrixDef_4
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have core_arithmetic_eq_of_has_deriv_lem : m ≤ i := by simpa using hi
  have h0 : IsCardLePred66 k a c i = 0 := by
    funext μ
    simp [IsCardLePred66, hza i core_arithmetic_eq_of_has_deriv_lem, deriv_card_coeff_prop_lem i core_arithmetic_eq_of_has_deriv_lem]
  simp [h0, AnalyticZeroFree.core_arithmetic_prop_lem_2, primeIntegralPrimeDef]

private theorem convex_measure_prop_of_card_zmod_lem_44 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    {m : ℕ} (hmn : m ≤ n) (ham : ConvexMeasureNs1910 m a) (abs_eq_lem_1044 : ConvexMeasureNs1910 m c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (val_fld_2332 : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (h_le_hyp_4526 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * primePrimeDef_20 p n a c - 2 * N.card * σ * sumIntegralZmodDef_2 p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have h_step_hyp_40506 := convex_measure_eq_lem_5034 ha σ
  have h_cont_hyp_160 := convex_measure_eq_lem_5034 hc σ
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_mem_hyp_1038 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases val_fld_2332 m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨h_step_hyp_36690, h_step_hyp_31348⟩ := hsupp m μ ha0
      have h_le_hyp_6916 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast polynomial_rings_lt_lem_106 m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have h_le_hyp_11494 : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have h_le_hyp_11510 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have h_step_hyp_9528 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast h_le_hyp_4526
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ core_arithmetic_exists_lem_758]
        nlinarith
      · nlinarith
  have h_log_supp_subset_hyp : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have h_coeff_eq_hyp_48 := ConvexMeasureNs1228.log_le_lem_1390 (p := p) (n := m) (fun m μ hμ => (h_mem_hyp_1038 m μ hμ).1) hlo hhi h_log_supp_subset_hyp
    (k := N.card) (by omega)
  rw [ConvexMeasureNs160.card_eq_of_zmod_lem_8 S hW h_step_hyp_40506 h_cont_hyp_160 h_mem_hyp_1038 N hk hd hE s, convex_measure_eq_lem_5244, convex_measure_eq_lem_5366,
    convex_measure_eq_lem_900 hmn (convex_measure_eq_lem_5034 ham σ) (convex_measure_eq_lem_5034 abs_eq_lem_1044 σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrable_eq_of_measurable_lem_24 {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (convex_measure_prop_lem_1812 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast polynomial_rings_lt_lem_106 m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (convex_measure_prop_lem_1812 m μ (fun h0 => h (by simp [h0])))

private theorem convex_measure_eq_lem_2424 (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (convex_measure_prop_lem_1812 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    primePrimeDef_20 p n a c = sumIntegralDef n a a + sumIntegralDef n c c := by
  unfold primePrimeDef_20
  rw [artin_galois_eq_of_prime_lem_82 hW hlo convex_measure_prop_lem_1812 convex_measure_prop_lem_1812, artin_galois_eq_of_prime_lem_82 hW hlo hcs hcs]

private theorem convex_measure_eq_of_measurable_prime_lem (hW : IsConvexMeasureIffPred8) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (abs_eq_lem_1044 : ∀ m, Measurable (c m)) (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (convex_measure_prop_lem_1812 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    sumIntegralZmodDef_2 p n a c = sumIntegralDef_12 n a - sumIntegralDef_12 n c := by
  unfold sumIntegralZmodDef_2 sumIntegralDef_12
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (matrix_linear_eq_lem_80 p) := h_step_hyp_47430 ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, integral_eq_of_prime_lem (p := p)]
  · rw [← integral_sub (integrable_eq_of_measurable_lem_24 ham polynomial_rings_lt_lem_106 convex_measure_prop_lem_1812 m) (integrable_eq_of_measurable_lem_24 abs_eq_lem_1044 hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (h_step_hyp_47430 ▸ ⟨(convex_measure_prop_lem_1812 m μ h').1, lt_of_lt_of_le (convex_measure_prop_lem_1812 m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (h_step_hyp_47430 ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [h_step_hyp_47430] at h
    exact h

end Rat

theorem convex_measure_ne_zero_lem_92 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ B : towerBound → Box Q, MatrixLinearNs1134 B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨h_step_hyp_9946, h_step_hyp_29188⟩ := zmod_lt_lem c₁
  refine ⟨max h_step_hyp_9946 1, fun c hc w sc g h_le_hyp_14146 hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624
    σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs1 h_exp_le_hyp_142 B hB => ?_⟩
  have h_mem_hyp_1054 : h_step_hyp_9946 ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_55652 : sc.T ^ c ≤ g.β := h_le_hyp_14146.2.2.2.1
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_mem_hyp_1064 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have val_fld_2332 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.val_fld_5682 ()
    have hH : 0 ≤ H := by linarith [hC.convex_measure_eq_zero_lem_708]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_mem_hyp_1064 hH) hQ
      _ ≤ _ := h
  have h_coeff_eq_hyp_48 := h_step_hyp_29188 c h_mem_hyp_1054 e J hν hk h_mem_hyp_2636 hC.convex_measure_eq_zero_lem_708 h_step_hyp_12624 hC.log_le_fld_70 val_fld_2332 σ' hσ1 hΛ R hR1 h_le_hyp_668 s hs1 h_exp_le_hyp_142 h_le_hyp_14146.1.1 B hB
  have hgp := MatrixLinearNs2680.inj_zmod_ne_of_log_lem c hc1 sc g h_le_hyp_14146 ν hν h_mem_hyp_2636 hC.convex_measure_eq_zero_lem_708 hC.log_le_fld_70 h_step_hyp_12624 s hs1 h_exp_le_hyp_142
  obtain ⟨P, h_step_hyp_36616, ⟨h7, hinj, hsne⟩, h_step_hyp_4358⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hgp h_coeff_eq_hyp_48)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have h_step_hyp_49020 := sc.computable_exists_lem_38 P h_step_hyp_36616
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have h_le_hyp_12118 : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ h_le_hyp_5008 (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 h_step_hyp_49020.2 _) (by positivity)) (hC.prop_fld_720 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_hyp_5008)
    exact_mod_cast h1.trans h
  obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := AnalyticZeroFree.zmod_ne_of_prime_lem_2 (X := fun α o => B o α) hB hPQ
  have h_step_hyp_41114 : CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α) := by
    refine ⟨h_step_hyp_57612, fun α => (h_step_hyp_29080 α).trans ?_⟩
    have h_lt_hyp_742 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_lt_hyp_2036 : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ h_lt_hyp_742]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using h_le_hyp_12118
      _ ≤ sc.τ * Q α := mul_le_mul h_le_hyp_14146.1.2 (hQP α) (by positivity) (le_trans (by positivity) h_le_hyp_14146.1.2)
  have h_inj_hyp_216 : Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : PrimeZmodPrimeStruct P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have h_step_hyp_47926 := MatrixLinearNs2680.core_arithmetic_le_lem_5394 w P h7 e (fun α => (J α).convex_measure_eq_lem_2594) hC.CombinatoricsGraphNs350 ν σ' s h_step_hyp_57612
  have hd := h_step_hyp_4358 E h_step_hyp_41114 h_inj_hyp_216 hsK _ h_step_hyp_47926.1
  rw [h_step_hyp_47926.2] at hd
  set X := norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν) (MatrixLinearNs2680.primeZmodDef_6 w P h7 sc.n e st σ' E)
    (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have h_step_hyp_61424 : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have h_le_hyp_15048 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith
    have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo h_le_hyp_15048
    have h_eq_hyp_7754 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi h_lt_hyp_202
    have hcard : (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 (P : ℕ) ν).card = k := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.card_zmod_eq_lem_24 hinj
    have hwit := convex_measure_prop_of_card_zmod_lem_44 (w.sys        P h7) w.matrix_linear_mem_lem_64 (a := st (e.up ())) (c := st (e.lo ()))
      (J _).convex_measure_eq_lem_2594 (J _).convex_measure_eq_lem_2594 hC.depth (hC.convex_measure_eq_lem_2594 _) (hC.convex_measure_eq_lem_2594 _)
      (fun j μ _ => ⟨(hC.CombinatoricsGraphNs350 () j  μ).1, (hC.CombinatoricsGraphNs350 () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, h_eq_hyp_3760]
        exact le_trans (by exact_mod_cast hσ1) h_le_hyp_11510))
      (by rw [h_eq_hyp_7754, h_eq_hyp_3760]; exact hhi)
      (fun j μ h => by rw [h_eq_hyp_3760, h_eq_hyp_7754]; exact hs _ j μ h)
      (MatrixLinearNs2680.matrix_linear_eq_of_prime_zmod_lem                 h_step_hyp_57612 (MatrixLinearNs2680.matrix_linear_ne_lem_100 e))
      (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [h_eq_hyp_3760]; exact h_le_hyp_11510))
      (fun j μ => (hC.CombinatoricsGraphNs350 () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, h_eq_hyp_7754, hcard]
        exact h_le_hyp_4526))
      (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 (P : ℕ) s)
    have h_le_hyp_84 : sc.lo ≤ ((P : ℕ) : ℝ) := h_step_hyp_49020.1
    rw [convex_measure_eq_lem_2424 w.matrix_linear_mem_lem_64 h_le_hyp_84 (J _).supp (J _).supp,
      convex_measure_eq_of_measurable_prime_lem w.matrix_linear_mem_lem_64 h_le_hyp_84 (J _).convex_measure_eq_lem_2594.1 (J _).convex_measure_eq_lem_2594.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [h_eq_hyp_7754] at hwit
    have hsq : sumDef_196 sc.n st = sumIntegralDef sc.n (st (e.up ())) (st (e.up ())) +
        sumIntegralDef sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold sumDef_196
      rw [(MatrixLinearNs2680.matrix_linear_ne_lem_48 e).1,       Finset.sum_pair (MatrixLinearNs2680.matrix_linear_ne_lem_48 e).2]
    have matrix_linear_eq_lem_5466 : sumDef_172 e sc.n st = sumIntegralDef_12 sc.n (st (e.up ())) - sumIntegralDef_12 sc.n (st (e.lo ())) := by
      unfold sumDef_172
      rw [Fintype.sum_unique]
    have h_mvpoly_poly_hyp_44 : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * sumDef_196 sc.n st - 2 * ((k : ℝ) * σ') * sumDef_172 e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, matrix_linear_eq_lem_5466]
      have : X ^ 2 = norm_integral_eq_of_measurable_lem (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν)
          (fun v => zmodDef_164 (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * sumDef_196 sc.n st - 2 * ((k : ℝ) * σ') * sumDef_172 e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   h_mvpoly_poly_hyp_44 (by positivity)
      _ = _ := by
          field_simp
  · have h2 : norm_integral_eq_of_measurable_lem ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν)
        (MatrixLinearNs2680.primeZmodDef_6 w P h7 sc.n e st σ' E) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, ((w.core P).convex_measure_eq_lem_6734 _ 0).2]
      push_cast
      rfl
    have h1 : norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B) =
        norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B)) :=
      (MatrixLinearNs110.convex_measure_eq_lem_3584 P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.primeDef_126 P ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
      IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν)
        (MatrixLinearNs2680.primeZmodDef_6 w P h7 sc.n e st σ' E) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + norm_integral_eq_of_measurable_lem _ at h3
    rw [h2] at h3
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs1182
