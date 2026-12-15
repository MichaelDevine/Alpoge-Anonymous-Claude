module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart5
public import Proofs.MatrixLinear.MatrixLinearNs2680PrimeZmod6
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableLe40
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200
open ArtinDedekindLSeries.MatrixLinearNs2680 AnalyticZeroFree.Cone

private theorem convex_measure_eq_lem_6976 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : ConvexMeasureNs1910 m a) (hmn : m ≤ n) : ConvexMeasureNs1910 n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem convex_measure_ne_zero_lem_188 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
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
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      sc.ω.ConvexMeasureNs2124 (1 / 4) fun P =>
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 (fun ω α => E α ω) →
          (∀ α, card_abs_prod_le_lem (fun ω => E α ω ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) ω) ≤ sc.τ) →
          tensorLiouvilleDef_126 (w.A.primeDef_126 P ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
          (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤
            tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (convexMeasureDef_300 g m l L) (E α)) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.zmod_lt_lem c₁
  refine ⟨max cS 1, fun c hc w sc g h_le_hyp_14146 hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi h_exp_hyp_76 J k ν hν hk h_mem_hyp_2636
    h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_11636 => ?_⟩
  have h_mem_hyp_1054 : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) :=
    ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_5558 ArtinDedekindLSeries.PolynomialRingsNs34.convex_measure_eq_lem_6780 _ h_step_hyp_11636
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := h_le_hyp_14146.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have val_fld_2332 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.val_fld_5682 ()
    have h_ne_zero_hyp_280 : 0 ≤ H := by linarith [hCS.convex_measure_eq_zero_lem_708]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_280) (Nat.cast_nonneg _)
    exact h3.trans h1
  have h_coeff_eq_hyp_48 := hS0 c h_mem_hyp_1054 e J hν hk h_mem_hyp_2636 hCS.convex_measure_eq_zero_lem_708 h_step_hyp_12624 hCS.log_le_fld_70 val_fld_2332 σ' hσ hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 h_le_hyp_14146.1.1 _ hB
  have h_step_hyp_58940 := inj_zmod_ne_of_log_lem c hc1 sc g h_le_hyp_14146 ν hν h_mem_hyp_2636 hCS.convex_measure_eq_zero_lem_708 hCS.log_le_fld_70 h_step_hyp_12624 s hs h_exp_le_hyp_142
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ h_coeff_eq_hyp_48 h_step_hyp_58940) (by norm_num) fun P _ hP E h_step_hyp_57612 h_step_hyp_29080 => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_hyp_41114 : CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) := ⟨h_step_hyp_57612, h_step_hyp_29080⟩
  have h_inj_hyp_216 : Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : PrimeZmodPrimeStruct P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (PrimeZmodPrimeStruct P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have h_step_hyp_19264 : ∀ α, ConvexMeasureNs1910 sc.n (st α) := fun α => convex_measure_eq_lem_6976 (hCS.convex_measure_eq_lem_2594 α) hCS.depth
  obtain ⟨coreArithmeticDef_2740, h_step_hyp_20578⟩ := core_arithmetic_le_lem_5394 w P h7 e h_step_hyp_19264 hCS.CombinatoricsGraphNs350 ν σ' s h_step_hyp_57612
  have hd := hP1 E h_step_hyp_41114 h_inj_hyp_216 hsK _ coreArithmeticDef_2740
  rw [h_step_hyp_20578] at hd
  have h_step_hyp_52250 : Loc B' := (MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_11636).1
  set X := w.A.primeDef_126 P ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
    (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) with hX
  set y := primeZmodDef_6 w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν) y
    (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s))) with h_step_hyp_54166
  have h_eq_hyp_7806 : tensorLiouvilleDef_126 X (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤ tensorLiouvilleDef_126 Y (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') + dist X Y * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') := by
    have h4 := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') X Y
    rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') X, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have h_step_hyp_12298 : tensorLiouvilleDef_126 Y (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') = tensorLiouvilleDef_126 (((k : ℝ≥0) * σ')⁻¹ • zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν) y
      (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s)) (IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' B') := by
    rw [h_step_hyp_54166, ← (w.core P).convex_measure_eq_zero_lem_566, ← (w.core P).convex_measure_iff_lem_276 h_step_hyp_52250, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  have h_measurable_hyp_60 : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have h_le_hyp_860 : ConvexMeasureNs1910 sc.n (convexMeasureDef_300 g m l L) := convex_measure_lt_of_measurable_lem hCS.depth h_measurable_hyp_60
  have hle : ∀ α j μ, st α j μ ≤ convexMeasureDef_300 g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.convex_measure_eq_lem_2594 α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [convexMeasureDef_300, core_arithmetic_prop_of_matrix_lem, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := matrix_linear_prop_of_prime_inj_lem (w.sys P h7) w.matrix_linear_mem_lem_64 e h_step_hyp_19264 hCS.CombinatoricsGraphNs350 h_le_hyp_860 hle hsupp ν hk hinj σ' hσ h_le_hyp_11510 h_le_hyp_4526 s
    (E := fun ω α => E α ω) h_step_hyp_57612 h_step_hyp_52250
  have h_ncard_lt_hyp : (w.core P).convexMeasureDef_4 (ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n (fun _ => convexMeasureDef_300 g m l L) fun ω α => E α ω) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (convexMeasureDef_300 g m l L) (E α) := by
    rw [ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208]
    simp [CombinatoricsGraphNs232.cone_2, h7]
  have prod_prop_lem : tensorLiouvilleDef_126 Y (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun α => w.cone_2 P sc.n (convexMeasureDef_300 g m l L) (E α))
      (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') := by
    rw [h_step_hyp_12298, ← h_ncard_lt_hyp, ← (w.core P).convex_measure_iff_lem_276 h_step_hyp_52250, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
    exact hfr
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [convex_measure_eq_lem_5852 h_step_hyp_52250, (MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_11636).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have h_le_hyp_11598 : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd h_step_hyp_16176 (convex_measure_eq_zero_lem_728 _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h_le_hyp_11598 (Real.sqrt_nonneg _)
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312
