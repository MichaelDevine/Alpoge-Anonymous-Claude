module

public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1378ConvexMeasure14
public import Proofs.ConvexMeasure.ConvexMeasureNs1134MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1506ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs134LogCardSum
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumLe692
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.AnalyticZeroFreeMatrixMatrix212
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1068LogInjNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2104
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440 AnalyticZeroFree.CombinatoricsGraphNs730
set_option maxHeartbeats 800000 in
open Classical in
theorem convex_measure_le_lem_2976 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : ConvexMeasureNs2026.Data2 w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B'))) ≤ δ →
      sc.ω.ConvexMeasureNs2124 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((ConvexMeasureNs1378.convexMeasureDef_14 ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((ConvexMeasureNs1378.convexMeasureDef_14 ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
          (∀ u, z (primePrimeDef_10 P (ConvexMeasureNs1378.convexMeasureDef_14 ν v) u) = w.A.primeDef_126 P (D.z u)) →
          k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st + lo * sumDef_504 e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹)) *
                  √(sumDef_196 sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹))) ≤
            tensorLiouvilleDef_126 (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primePrimeDef_10 P (ConvexMeasureNs1378.convexMeasureDef_14 ν v))) z ((s : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
              (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) := by
  obtain ⟨artinGaloisDef_1328, hL⟩ := ConvexMeasureNs1506.convex_measure_le_lem_4044 hS (c₁ + 1)
  obtain ⟨matrixDef_284, hR⟩ := ConvexMeasureNs1134.convex_measure_le_lem_726 hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := ConvexMeasureNs134.convex_measure_le_lem_3686 hS c₁
  obtain ⟨h_le_hyp_6934, hU⟩ := ConvexMeasureNs134.convex_measure_le_lem_2054
  refine ⟨artinGaloisDef_1328 + matrixDef_284 + cN + h_le_hyp_6934 + 20, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp hhi hlh
    CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hΘ J k ν h_inj_hyp_180 prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 h_step_hyp_48318 B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D δ hδ hD h_eq_hyp_3386
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have prop_fld_734 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ val_fld_2864 (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have h_tendsto_hyp_2 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have h_step_hyp_8350 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := h_tendsto_hyp_2.trans prop_fld_734
  have hR' := h_step_hyp_6722
  unfold ConvexMeasureNs326 ArtinGaloisNs1314 at hR'
  obtain ⟨⟨-, -⟩, -, -, h_step_hyp_55652, -, -, -, -, h_mem_hyp_2592⟩ := hR'
  have h_ne_zero_hyp_1696 := g.val_fld_5168
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_le_hyp_2972 : 1 < g.β := by linarith
  have h_le_hyp_13692 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans h_le_hyp_13692
  have h_card_le_hyp_88 : (Fintype.card σ : ℝ) ≤ sc.T := h_closed_hyp_32.card_le.trans h_le_hyp_13692
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := σ'.2
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := le_trans h_step_hyp_16530 h_le_hyp_11510
  have h_le_hyp_15048 : (0 : ℝ) ≤ lo := by linarith
  have h_lt_hyp_202 : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_step_hyp_53260
  have h_step_hyp_61424 : 0 ≤ X := mul_nonneg (mul_nonneg h_le_hyp_11494 (by linarith)) val_fld_2864.le
  have h_le_hyp_470 : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_step_hyp_53260]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_step_hyp_16530, h_step_hyp_47444, val_fld_2864]) val_fld_2864.le
    linarith only [this]
  have h_eq_hyp_628 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_11494
    rw [h_step_hyp_53260]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) val_fld_2864.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_le_hyp_470, val_fld_5822]
  have h_le_hyp_8760 : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_le_hyp_470 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_eq_hyp_628 h1 (by positivity) h_step_hyp_61424
      _ = X ^ 3 := by ring
  have h_le_hyp_1782 := h_closed_hyp_32.convex_measure_eq_zero_lem_708
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.val_fld_550
  have prop_fld_2334 := CombinatoricsGraphNs1068.log_inj_ne_of_abs_lem sc.ω ν h_inj_hyp_180 h_le_hyp_1782 h_step_hyp_12624 s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258
  have h_ne_zero_hyp_1552 : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((h_closed_hyp_32.log_fld_2 α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J ν h_mem_hyp_2636 h_step_hyp_12624 s h_exp_le_hyp_142 B' Z h_step_hyp_11636
  have hM2 := hR c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 (min Θ sc.T) h_ne_zero_hyp_1552 B' Z h_step_hyp_11636 v core_arithmetic_eq_lem_15176
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 B' Z h_step_hyp_11636 v core_arithmetic_eq_lem_15176 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hM1 hM2) prop_fld_2334) ?_ ?_
  · linarith
  rintro P h_step_hyp_36616 ⟨⟨m1, log_sum_prod_exists_lem⟩, hinj, coeff_ne_zero_of_val_lem⟩
  refine ⟨hinj, coeff_ne_zero_of_val_lem, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_hyp_8564 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_hyp_31808 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
  have h_le_hyp_84 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have h_step_hyp_47216 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.combinatorics_graph_le_lem_1502
    nlinarith only [h1, h2, h3, h4, h_step_hyp_48318, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.polynomial_rings_lt_lem_40
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le val_fld_2864.le
    have h_eq_hyp_8490 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith [sc.tot_deg_le_lem_36]
    exact sc.prop_fld_2020.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have h_step_hyp_48100 := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_31808 _
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left polynomial_rings_eq_lem_1442 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 (X := fun α o => IsZmodZmodEqPred20 (B' o) (Z o) α) hUX hm
  have h_ideal_hyp_78 : CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => IsZmodZmodEqPred20 (B' o) (Z o) α) := by
    refine ⟨h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    exact hle α
  obtain ⟨hx, -, hy⟩ := m1 h_step_hyp_8564 E h_ideal_hyp_78
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_17000⟩ := log_sum_prod_exists_lem h_step_hyp_8564 E h_ideal_hyp_78
  rw [heq1] at h_step_hyp_17000
  have hst : ∀ α, ConvexMeasureNs1910 sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_closed_hyp_32.convex_measure_eq_lem_2594 α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_closed_hyp_32.depth hj)⟩
  have h_ne_zero_hyp_1010 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ coeff_ne_zero_of_val_lem
    obtain ⟨i, -, hi'⟩ := h_closed_hyp_32.supp α j μ coeff_ne_zero_of_val_lem
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi'
    have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 h_ne_zero_hyp_1696.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ coeff_ne_zero_of_val_lem).2]⟩
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_le_hyp_11368 : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_eq_hyp_1636 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have h_le_hyp_8126 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_le_fld_60, h_le_hyp_11368, core_arithmetic_le_lem_1142]
  have h_le_hyp_12334 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_11818 h_le_hyp_11494
    linarith only [this, h_le_hyp_4526]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_step_hyp_47216 _ (mul_nonneg (by positivity) h_lt_hyp_202) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [h_le_hyp_8126, core_arithmetic_le_lem_1142]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_le_hyp_12334 h_lt_hyp_202 (mul_nonneg (by positivity) (by linarith))
    have matrix_linear_eq_lem_9940 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have matrix_linear_eq_lem_662 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h5, h_le_hyp_8760, hT]
  have h_le_hyp_822 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, core_arithmetic_exists_lem_758, mul_nonneg (sq_nonneg (sc.n : ℝ)) core_arithmetic_exists_lem_758]
    have h2 := mul_le_mul_of_nonneg_right h1 h_lt_hyp_202
    linarith
  have hsq : sumDef_196 sc.n st ≤ Fintype.card σ * m :=
    ConvexMeasureNs134.card_le_lem_180 h_closed_hyp_32.convex_measure_eq_lem_2594 h_closed_hyp_32.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_closed_hyp_32.depth) h_le_hyp_8126
  have h_sqrt_hyp_48 : sumDef_196 sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_card_le_hyp_88 h_le_hyp_7224 (Nat.cast_nonneg _) val_fld_2864.le
    nlinarith only [this, hsq]
  have h_log_hyp_64 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_card_le_hyp_88, val_fld_2864, hT]
  have haN : √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_sqrt_hyp_48, h_log_hyp_64, h_card_le_hyp_88, val_fld_5822])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have h_le_hyp_7376 : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_log_hyp_64, val_fld_5822])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) ≤
      √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_zmod_eq_hyp_50
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (mvpoly_poly_eq_lem_28 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z) = 0 := by
        show (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780
            (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u))).Y (mvpoly_poly_eq_lem_28 B' Z) ⊞₂
            (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (mvpoly_poly_eq_lem_28 B' Z o).1) = 0
        rw [h1, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852]
        show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = 0
        simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_integral_eq_of_measurable_lem]
    · have h := (hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν u) (h_step_hyp_12624 u) B' Z h_step_hyp_11636).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_step_hyp_18182 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))) ≤
      √(sumDef_196 sc.n st + Fintype.card σ) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_zmod_eq_hyp_50
    · have h0 : (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) = 0 := by
        show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = 0
        simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
      rw [h0]
      simp [norm_integral_eq_of_measurable_lem]
    · have h := (hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J s h_exp_le_hyp_142 B' Z h_step_hyp_11636).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_step_hyp_25972 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J s h_exp_le_hyp_142 B' Z h_step_hyp_11636
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have h_ne_zero_hyp_1776 : 0 ≤ √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := Real.sqrt_nonneg _
  have h_step_hyp_20166 : √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) ≤ 4 := by
    have h_lt_hyp_1466 : (0 : ℝ) < CoreArithmeticNs2996 := by linarith
    have h1 : Real.log CoreArithmeticNs2996 ≤ CoreArithmeticNs2996 := (Real.log_le_sub_one_of_pos h_lt_hyp_1466).trans (by linarith)
    have h2 : 10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996 ≤ 4 ^ 2 := by
      rw [div_le_iff₀ h_lt_hyp_1466]; nlinarith
    calc √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h_step_hyp_36098 : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_card_le_hyp_88, val_fld_5822])
      _ = sc.T := Real.sqrt_sq val_fld_2864.le
  have h_le_hyp_9040 : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_zmod_eq_hyp_50
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := h_zmod_eq_hyp_50
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have h_le_hyp_10372 : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans h_step_hyp_17000
  have h_step_hyp_28024 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_1776
    linarith
  have h_step_hyp_1032 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) ≤ sc.T * 4 :=
      mul_le_mul h_step_hyp_36098 h_step_hyp_20166 h_ne_zero_hyp_1776 val_fld_2864.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) h_ne_zero_hyp_1776)
    have a3 := mul_le_mul_of_nonneg_right a1 val_fld_2864.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, h_step_hyp_8350, val_fld_5822]
  have h_eq_hyp_6070 : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y
      (mvpoly_poly_eq_lem_28 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have h_step_hyp_6654 : ∑ u, (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y
        (mvpoly_poly_eq_lem_28 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y
          (mvpoly_poly_eq_lem_28 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) h_step_hyp_8350
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h_le_hyp_11818 (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [val_fld_5822]
      linarith
    have val_fld_6406 : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have h_step_hyp_15620 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [h_step_hyp_25972, h_le_hyp_7376, h_step_hyp_1032, val_fld_6406]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_le_hyp_8126, val_fld_5822])
        _ = sc.T := Real.sqrt_sq val_fld_2864.le
    exact CombinatoricsGraphNs1068.polynomial_rings_le_lem_736 hT h_le_hyp_11494 h_le_hyp_15048 (hlh.trans h_le_hyp_12334) hsn h_step_hyp_6654 h_step_hyp_15620 h_le_hyp_8760 (Real.sqrt_nonneg _) h_step_hyp_47216
  have hzx : ∀ u : Fin k, dist (z (primePrimeDef_10 P (ConvexMeasureNs1378.convexMeasureDef_14 ν v) u.castSucc))
      (σ' • w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans (hD u)
  have hz₀ : dist (z (primePrimeDef_10 P (ConvexMeasureNs1378.convexMeasureDef_14 ν v) (Fin.last k)))
      (lo.toNNReal • w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← MatrixLinearNs110.convex_measure_eq_lem_6320]
    exact (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans h_eq_hyp_3386
  have key := ConvexMeasureNs1378.matrix_linear_prop_lem_148 w e st sc.n hst h_closed_hyp_32.CombinatoricsGraphNs350 h_closed_hyp_32.le_one hsupp h_le_hyp_3136 hlh hhi h_ne_zero_hyp_1010 P h_step_hyp_8564 h_le_hyp_822
    E h_step_hyp_57612 prop_fld_1940 ν v hinj s (fun u h => coeff_ne_zero_of_val_lem u h.symm) σ' hσ1 h_le_hyp_11510
    (fun u => w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)))
    (w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B'))))
    (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))))
    (δ := δ) hx ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_17000⟩ hy z hzx hz₀ hp h_eq_hyp_6070
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have val_fld_5594 : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_11494) hε'0))
        (mul_nonneg h_le_hyp_15048 h_le_hyp_10372)
    refine (mul_le_mul_of_nonneg_left h_step_hyp_18182 val_fld_5594).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left h_tendsto_hyp_2 (mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_11494)
    have h2 := mul_le_mul_of_nonneg_left h_step_hyp_28024 h_le_hyp_15048
    linarith
  · have hS : σ' * ∑ u, (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y
        (mvpoly_poly_eq_lem_28 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y
          (mvpoly_poly_eq_lem_28 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) h_tendsto_hyp_2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 h_le_hyp_11494
      have e1 : (σ' : ℝ) * (k * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add h_step_hyp_25972 h_step_hyp_28024) h_le_hyp_15048
    have hS0 : 0 ≤ k * (σ' * (√(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := mul_nonneg h_le_hyp_9040 h_ne_zero_hyp_1776
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg core_arithmetic_exists_lem_758 (mul_nonneg h_le_hyp_11494 (by linarith))) (mul_nonneg h_le_hyp_15048 (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right h_tendsto_hyp_2 hS0)
    linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2104
