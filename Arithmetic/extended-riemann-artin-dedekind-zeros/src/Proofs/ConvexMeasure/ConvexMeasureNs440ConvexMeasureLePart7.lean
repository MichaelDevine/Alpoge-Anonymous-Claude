module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.ConvexMeasureNs1872ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs270CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1554CoreArithmetic2768
public import Proofs.MatrixLinear.ConvexMeasureNs1044CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2222ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs134LogCardSum
public import Proofs.ConvexMeasure.ConvexMeasureUnit
public import Proofs.ConvexMeasure.ConvexMeasureNs1120SumLe944
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_2068 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) → (∀ u, D.R u = R) →
      (∀ u, D.z u = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) := by
  obtain ⟨matrixDef_390, hM⟩ := ConvexMeasureNs1872.convex_measure_le_lem_2728 hS (c₁ + 10)
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs2110.convex_measure_le_lem_896 hS (c₁ + 10)
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs2110.convex_measure_le_lem_70 hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := ConvexMeasureNs134.convex_measure_le_lem_3686 hS (c₁ + 10)
  refine ⟨matrixDef_390 + coreArithmeticDef_2748 + artinGaloisDef_92 + cN + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 hΘ
    J k ν h_inj_hyp_180 hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 h_le_hyp_866 hDz
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_7140 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_le_hyp_1780 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hUX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  set J' := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with hJ'
  set y := (IsZmodZmodEqPred6 e J' s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with h_step_hyp_12596
  set X : Fin k → w.A.M.F := fun u => (zmodDef_364 e J' (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z) with h_step_hyp_53260
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_step_hyp_18830
  have h_le_hyp_1724 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_le_hyp_1830 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_2542 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have val_fld_2864 : sc.T ≠ 0 := by positivity
    rw [h_step_hyp_18830, pow_add]
    field_simp
    rfl
  have hw0 : 0 ≤ hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h_step_hyp_31534 : ∀ u, w.ConvexMeasureNs14 (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν u) (h_step_hyp_12624 u) _ h_step_hyp_11636
  have h_card_lt_hyp : ∀ u : Fin k, ((fun _ => σ') u : ℝ) * ((fun _ => sc.G ^ 4) u + (fun _ => o) u) + 4 ≤ R := by
    intro u
    have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
    have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      rw [this]; gcongr; linarith
    have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    show (σ' : ℝ) * (sc.G ^ 4 + o) + 4 ≤ R
    nlinarith
  obtain ⟨D', h_step_hyp_44580, h_step_hyp_62674, hfin, h_step_hyp_1900, h_step_hyp_3732, h_step_hyp_26934⟩ :=
    ConvexMeasureNs2222.convex_measure_le_lem_2032 w D R h_le_hyp_866 X (fun _ => σ') (fun _ => hσ1) (fun _ => sc.G ^ 4) (fun _ => sc.G ^ 20)
      (fun _ => o) h_step_hyp_31534 h_card_lt_hyp hDz
  have hg' : ∀ u, D'.g u = convexMeasureDef_306 (ν u) := fun u => by rw [h_step_hyp_44580]; exact h_eq_hyp_986 u
  have h_step_hyp_7614 : ∀ u, dist (D'.z u) (σ' • X u) ≤ σ' * o + 4 := fun u => h_step_hyp_3732 u
  have prop_fld_1244 : (0 : ℝ) ≤ σ' * o + 4 := by positivity
  have h_step_hyp_56812 := hM c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 lo hi hsupp hhi hlh J ν h_inj_hyp_180 h_mem_hyp_2636 h_step_hyp_12624
    σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 D' (σ' * o + 4) prop_fld_1244 h_step_hyp_7614
  rw [← h_step_hyp_18830] at h_step_hyp_56812
  have h_step_hyp_16176 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu B' Z h_step_hyp_11636
  have h_le_hyp_15308 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ sumDef_196 sc.n st + o := by rw [h_step_hyp_18830]; exact (h_step_hyp_16176 s h_exp_le_hyp_142).1
  have h_step_hyp_40618 : ∀ u, norm_integral_eq_of_measurable_lem (X u) ^ 2 ≤ 2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_step_hyp_18830]; exact (h_step_hyp_16176 (ν u) (h_step_hyp_12624 u)).2.1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := h_le_hyp_7140.trans h_le_hyp_11510
  obtain ⟨hsq, -, hPl, h_log_hyp_64⟩ := ConvexMeasureNs1856.card_le_lem_382 (by omega : 1 ≤ c) h_closed_hyp_32 hsupp h_le_hyp_3136 hhi
  have h_finrank_hyp_70 : (Fintype.card σ : ℝ) ≤ sc.T := h_closed_hyp_32.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_sum_hyp_202 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_log_eq_hyp_6 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_mem_hyp_3830 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (h_log_hyp_64 α₀).trans (h_closed_hyp_32.log_fld_2 α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (h_log_hyp_64 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 / 100 := by nlinarith
  have val_fld_6406 : 0 ≤ sc.T ^ 2 := sq_nonneg _
  have h_sqrt_hyp_48 : sumDef_196 sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases h_mem_hyp_3830 with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul h_finrank_hyp_70 hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have sqrt_le_lem_32 : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set IsMvpolyPolyLePred38 := √(sumDef_196 sc.n st + Fintype.card σ) with h_le_hyp_1480
  set h_log_card_eq_hyp := √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with h_step_hyp_2204
  set artinGaloisDef_1172 := √(2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with h_le_hyp_11880
  have h_le_hyp_13478 : norm_integral_eq_of_measurable_lem y ≤ IsMvpolyPolyLePred38 := by
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | h_step_hyp_12912
    · have hy0 : y = 0 := by
        show ConvexMeasureNs1988.IsConvexMeasureEqPred134 J' _ = 0
        simp [ConvexMeasureNs1988.IsConvexMeasureEqPred134, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
      rw [hy0, convex_measure_iff_lem_362]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have h_le_hyp_11108 : IsMvpolyPolyLePred38 ≤ sc.T := sqrt_le_lem_32 _ _ (by linarith) (by linarith)
  have h_le_hyp_9854 : artinGaloisDef_1172 ≤ sc.T := by
    apply sqrt_le_lem_32 _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_sum_hyp_202.trans (mul_le_mul_of_nonneg_right h_finrank_hyp_70 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_step_hyp_34626 : h_log_card_eq_hyp ≤ artinGaloisDef_1172 := Real.sqrt_le_sqrt (by linarith)
  have h_step_hyp_7194 : ∀ u, norm_integral_eq_of_measurable_lem (X u) ≤ artinGaloisDef_1172 := fun u => Real.le_sqrt_of_sq_le (by
    have := h_step_hyp_40618 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have h_le_hyp_3380 : IsMvpolyPolyLePred38 ≤ 2 * Fintype.card σ * Θ := by
    rcases h_mem_hyp_3830 with h0 | ⟨h1, h_le_hyp_10286, -⟩
    · have hs0 : sumDef_196 sc.n st ≤ 0 := by rw [h0] at hsq; simpa using hsq
      rw [h0]; simp only [mul_zero, zero_mul]
      rw [h_le_hyp_1480, h0, add_zero]
      exact Real.sqrt_eq_zero'.2 hs0 |>.le
    · apply sqrt_le_lem_32 _ _ (by positivity)
      have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_le_hyp_6188 (by linarith)
      have h3 : (1 : ℝ) ≤ 2 * Fintype.card σ * Θ := by
        have := one_le_mul_of_one_le_of_one_le h1 h_le_hyp_10286
        linarith
      have h4 : 2 * Fintype.card σ * Θ ≤ (2 * Fintype.card σ * Θ) ^ 2 := le_self_pow₀ h3 (by norm_num)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_le_hyp_10286
      linarith
  set h_eq_hyp_5010 := D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with h_step_hyp_57926
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : norm_integral_eq_of_measurable_lem h_eq_hyp_5010 ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4) := by
    refine (ConvexMeasureNs1120.sum_le_lem_944 D' hp0).trans ?_
    calc ∑ v, norm_integral_eq_of_measurable_lem (D'.z v) ≤ ∑ _v : Fin k, (σ' * o + 4 + σ' * artinGaloisDef_1172) :=
          Finset.sum_le_sum fun v _ => ConvexMeasureNs1120.convex_measure_le_lem_3782 (h_step_hyp_7614 v) (h_step_hyp_7194 v)
      _ = k * (σ' * artinGaloisDef_1172 + σ' * o + 4) := by simp; ring
  have h_le_hyp_8294 : norm_integral_eq_of_measurable_lem h_eq_hyp_5010 ≤ k * (σ' * sc.T + σ' + 4) := by
    refine hNF.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (σ' : ℝ) * artinGaloisDef_1172 ≤ σ' * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_9854 (by positivity)
    have h2 : (σ' : ℝ) * o ≤ σ' := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_1830 (by positivity : (0 : ℝ) ≤ σ'); simpa using this
    linarith
  have h_step_hyp_56996 : y.integrable_integral_eq_of_tendsto_lem = 0 := (IsZmodZmodEqPred6 e J' s).mean _ hUX
  have hyA : w.ConvexMeasureNs14 y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J s h_exp_le_hyp_142 _ hUX
  have h_le_hyp_1782 := h_closed_hyp_32.convex_measure_eq_zero_lem_708
  have h_log_hyp_444 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := h_closed_hyp_32.log_le_fld_70.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have h_log_le_hyp_52 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_log_hyp_368 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_log_hyp_424 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v => h_log_hyp_368 _ (h_step_hyp_12624 v)
  set PolynomialRingsNs1248 : ℝ := (D'.PolynomialRingsNs1248 : ℝ) with h_step_hyp_48424
  set S : ℝ := PolynomialRingsNs1248 + norm_integral_eq_of_measurable_lem h_eq_hyp_5010 + sc.G ^ 4 + 2 with h_step_hyp_43226
  set K : ℝ := o ^ 2 / (8 * S + 4 * PolynomialRingsNs1248 + 1) with h_step_hyp_26958
  have h_step_hyp_53190 : 0 ≤ PolynomialRingsNs1248 := Nat.cast_nonneg _
  have val_fld_2790 : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := convex_measure_eq_zero_lem_728 h_eq_hyp_5010; linarith
  have hden : 0 < 8 * S + 4 * PolynomialRingsNs1248 + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have h_step_hyp_7174 : o ^ 2 = 8 * (S * K) + 4 * (PolynomialRingsNs1248 * K) + K := by
    have : K * (8 * S + 4 * PolynomialRingsNs1248 + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : PolynomialRingsNs1248 + |h_eq_hyp_5010.integrable_integral_eq_of_tendsto_lem| + 2 * o ≤ S := by
    have := FilteredRingGrading.abs_le_lem_1098 (convex_measure_eq_lem_2252 w.A) h_eq_hyp_5010
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [convex_measure_eq_zero_lem_728 h_eq_hyp_5010]
  have h_eq_hyp_1778 : PolynomialRingsNs1248 ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.PolynomialRingsNs1248 ≤ k * R := by
      unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
      calc ∑ v, D'.R v ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => by rw [h_step_hyp_62674]; exact (h_le_hyp_866 v).le
        _ = k * R := by simp
    have h2 : PolynomialRingsNs1248 ≤ (k : ℝ) * R := by rw [h_step_hyp_48424]; exact_mod_cast h1
    exact h2.trans (mul_le_mul h_le_hyp_1780 h_le_hyp_668 (Nat.cast_nonneg _) (by linarith))
  have h_sum_le_hyp_126 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d (hfin v)
  have h_sum_hyp_326 : ∑ v, w.d.D (D'.z v) ≤ k * (σ' * sc.G ^ 20) := by
    calc ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin k, (σ' : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_step_hyp_1900 v
      _ = k * (σ' * sc.G ^ 20) := by simp
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  have h_coeff_eq_hyp_48 : o + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ := by
    rw [← h_step_hyp_18830]
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (1 + sc.T) :=
      mul_le_mul h1 h_log_hyp_444 h_log_le_hyp_52 (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 h_le_hyp_6862.le
    linarith
  have hε := CoreArithmeticNs1554.core_arithmetic_prop_lem_2768 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := k) (PolynomialRingsNs1248 := PolynomialRingsNs1248) (NF := norm_integral_eq_of_measurable_lem h_eq_hyp_5010)
    (S := S) (K := K) (Λ := sc.ω.Λ) (h_sum_hyp_298 := ∑ v, w.d.D (D'.z v)) (convex_measure_eq_lem_7126 := MatrixLinearNs.convex_measure_eq_lem_7126 w D' sc.T)
    (IsAbsSumIffPred2 := MatrixLinearNs.logPrimeSumDef_6 w D' sc.T) c₁ c hT h_step_hyp_47444 h_le_hyp_7140 (Nat.cast_nonneg _) h_le_hyp_1780 h_step_hyp_18830 h_step_hyp_53190 h_eq_hyp_1778 (convex_measure_eq_zero_lem_728 _) h_le_hyp_8294
    rfl rfl h_sum_le_hyp_126 h_sum_hyp_326 rfl rfl (by omega) hΛ h_coeff_eq_hyp_48
  have h_prod_hyp_16 := ConvexMeasureNs1044.matrix_linear_prop_of_log_abs_lem w sc.ω D' ν hg' hfin h_log_hyp_424 s h_sum_hyp_34 (h_log_hyp_368 _ h_exp_le_hyp_142) h_step_hyp_56996 hyA h_le_hyp_1724 hS hS' hK h_step_hyp_56812 hε
  clear_value K S PolynomialRingsNs1248
  rw [← h_step_hyp_48424, ← h_step_hyp_57926] at h_prod_hyp_16
  have hr : √(4 * PolynomialRingsNs1248 * K) ≤ o := by
    apply sqrt_le_lem_32 _ _ h_le_hyp_1724.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrt_le_lem_32 _ _ h_le_hyp_1724.le
      have : 0 ≤ PolynomialRingsNs1248 * K := by positivity
      linarith [hK.le]
    linarith only [this]
  have hdist : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) h_eq_hyp_5010 ≤ k * (3 * (σ' * o) + 10) := by
    have h := h_step_hyp_26934 ((s : ℚ), 1) hp0
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hI : tensorLiouvilleDef_126 h_eq_hyp_5010 y - k * (3 * (σ' * o) + 10) * norm_integral_eq_of_measurable_lem y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) y := by
    have h1 := abs_le_lem_896 y (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) h_eq_hyp_5010
    rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : norm_integral_eq_of_measurable_lem y * dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) h_eq_hyp_5010 ≤ norm_integral_eq_of_measurable_lem y * (k * (3 * (σ' * o) + 10)) :=
      mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 _)
    linarith only [h2, h3]
  exact CoreArithmeticNs270.combinatorics_graph_le_lem_1326 (k := k) (σ' := σ') (Y := norm_integral_eq_of_measurable_lem y) (IsMvpolyPolyLePred38 := IsMvpolyPolyLePred38) (artinGaloisDef_1172 := artinGaloisDef_1172) (NF := norm_integral_eq_of_measurable_lem h_eq_hyp_5010) (o := o)
    (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c) (Pl := Fintype.card Pl)
    (hw := hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) (MatrixLinearNs1734 := sumDef_196 sc.n st) (Dg := sumDef_172 e sc.n st) (h_log_card_eq_hyp := h_log_card_eq_hyp)
    schemes_curves_mem_lem_272 h_le_hyp_7140 hT h_le_hyp_1724.le h_le_hyp_1830 h_le_hyp_2542 (convex_measure_eq_zero_lem_728 _) h_le_hyp_13478 h_le_hyp_11108 (Real.sqrt_nonneg _) h_le_hyp_9854 (Real.sqrt_nonneg _) h_step_hyp_34626
    (h_mem_hyp_3830.imp id fun h => ⟨h.1, h.2.1⟩) h_le_hyp_3380 (Nat.cast_nonneg _) hPl (by exact_mod_cast (by omega : 60 ≤ c)) hw0
    (convex_measure_eq_zero_lem_728 _) hNF (Real.sqrt_nonneg _) hr (by positivity) he₀ h_prod_hyp_16 hI

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
