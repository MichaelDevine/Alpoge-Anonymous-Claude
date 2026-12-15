module
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs642ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1708

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

theorem convex_measure_le_of_log_lem_8 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    sumIntegralDef n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have polynomial_rings_lt_lem_106 : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold sumIntegralDef
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem convex_measure_eq_lem_6608 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    (hst : ∀ α, ConvexMeasureNs1910 m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : towerBound → Box Q) (hV : MatrixLinearNs1134 V) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => V ω α)).1 hV
  have h_step_hyp_22870 : ∀ α, (J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => V o α) ∈ absDef_476 w.A (fun o => V o α) :=
    fun α => ⟨(J α).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (hBc.1 α), (J α).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (hBc.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y V) ^ 2 =
      ∑ α, norm_integral_eq_of_measurable_lem ((J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => V o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
  have h_step_hyp_50300 : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have artin_galois_eq_lem_548 : ∀ α, norm_integral_eq_of_measurable_lem ((J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : norm_integral_eq_of_measurable_lem ((J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => V o α) ^ 2 - sumIntegralDef sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J α) (hBc.1 α))).2
    have e2 := convex_measure_le_of_log_lem_8 (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have matrix_linear_eq_lem_9940 : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_50300 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, norm_integral_eq_of_measurable_lem ((J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem convex_measure_le_lem_4234 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (x y : X) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 ≤ 2 * norm_integral_eq_of_measurable_lem x ^ 2 + 2 * norm_integral_eq_of_measurable_lem y ^ 2 := by
  rw [convex_measure_le_lem_3988]
  have h := le_abs_self (tensorLiouvilleDef_126 x y)
  have h' := abs_le_lem_606 x y
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)]

theorem log_sum_eq_lem_28 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : towerBound → Box Q}
    (hB : MatrixLinearNs1134 B) : H B = ∑ α, Real.log (Q α) := by
  rw [MatrixLinearNs1134.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem convex_measure_le_lem_3318 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        norm_integral_eq_of_measurable_lem ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh h_le_hyp_3136 Θ h_le_hyp_6188 h_step_hyp_55406 J u _ B' Z h_step_hyp_11636
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) val_fld_2864.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have h_le_hyp_11494 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) h_le_hyp_6188
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  have hV : MatrixLinearNs1134 fun o => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 (B' o) (Z o)) := MatrixLinearNs1134.comp hX1 (e.core_arithmetic_prop_lem_1088 u)
  have h_eq_hyp_4374 : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    convex_measure_eq_lem_6608 J hCS.convex_measure_eq_lem_2594 hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : MatrixLinearNs1134 B' := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_11636
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_11636
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => h_step_hyp_55406 α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_ne_zero_hyp_118 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have val_fld_4070 : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.prop_fld_278 α
    exact Real.log_le_log val_fld_4070 (by nlinarith)
  have h_supp_mem_hyp_60 : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => h_ne_zero_hyp_118 α).trans hQs
  have h_eq_hyp_8708 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [convex_measure_eq_lem_5852 hB'.1, log_sum_eq_lem_28 hB']
    exact hQs
  have hp1 := mul_nonneg h_le_hyp_11494 (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg h_le_hyp_11494 h_le_hyp_6660
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := convex_measure_le_lem_4234 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
      ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    rw [one_smul] at hsum
    have hY : (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z) =
        (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have h_lin_indep_hyp_18 : IsConvexMeasureEqPred184 (IsZmodEqPred16 e Z) Z := fun ω ω' h => by
      funext x
      simp only [IsZmodEqPred16, h]
    have hfB : IsConvexMeasureEqPred184 (IsZmodEqPred16 e B') B' := fun ω ω' h => by
      funext x
      simp only [IsZmodEqPred16, h]
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [convex_measure_eq_lem_5852 (Loc.convex_measure_eq_lem_7476 IsConvexMeasureExistsPred82.1 h_lin_indep_hyp_18)]
      exact (log_card_sum_le_lem_82 IsConvexMeasureExistsPred82.1 h_lin_indep_hyp_18).trans (by rw [log_sum_eq_lem_28 IsConvexMeasureExistsPred82]; exact h_supp_mem_hyp_60)
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [convex_measure_eq_lem_5852 (Loc.convex_measure_eq_lem_7476 hB'.1 hfB)]
      exact (log_card_sum_le_lem_82 hB'.1 hfB).trans (by rw [log_sum_eq_lem_28 hB']; exact hQs)
    have h3 := convex_measure_le_lem_4234 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B'))
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1708
