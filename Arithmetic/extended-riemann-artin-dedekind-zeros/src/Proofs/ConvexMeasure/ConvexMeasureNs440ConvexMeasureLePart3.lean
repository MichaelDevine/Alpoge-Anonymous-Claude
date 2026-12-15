module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.ConvexMeasureNs2104ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3356CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1554CoreArithmetic2768
public import Proofs.MatrixLinear.ConvexMeasureNs1044CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2222ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs134LogCardSum
public import Proofs.ConvexMeasure.ConvexMeasureUnit
public import Proofs.ConvexMeasure.ConvexMeasureNs1120SumLe944
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142
public import Proofs.CoreArithmetic.CoreArithmeticNs564CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

open Classical AnalyticZeroFree.CombinatoricsGraphNs730 in
set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_898 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      D.g (Fin.last k) = convexMeasureDef_306 v →
      D.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂
        lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st + lo * sumDef_504 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) := by
  obtain ⟨matrixDef_390, hM⟩ := ConvexMeasureNs2104.convex_measure_le_lem_2976 hS (c₁ + 10)
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs2110.convex_measure_le_lem_896 hS (c₁ + 10)
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs2110.convex_measure_le_lem_70 hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := ConvexMeasureNs134.convex_measure_le_lem_3686 hS (c₁ + 10)
  obtain ⟨h_le_hyp_6934, hU⟩ := ConvexMeasureNs134.convex_measure_le_lem_2054
  refine ⟨matrixDef_390 + coreArithmeticDef_2748 + artinGaloisDef_92 + cN + h_le_hyp_6934 + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 hΘ
    J k ν h_inj_hyp_180 hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D h_eq_hyp_986 h_le_hyp_866 hDz h_step_hyp_17800 h_step_hyp_33960
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_7140 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have prop_fld_1940 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by linarith
  have h_le_hyp_9228 : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_1780 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_le_hyp_10140 : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact h_mem_hyp_2636.trans h1
    nlinarith
  have hUX : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) := MatrixLinearNs1134.comp h_step_hyp_11636 convex_measure_eq_lem_6780
  set J' := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with hJ'
  set y := (IsZmodZmodEqPred6 e J' s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with h_step_hyp_12596
  set X : Fin k → w.A.M.F := fun u => (zmodDef_364 e J' (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z) with h_step_hyp_53260
  set X₀ : w.A.M.F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')) with h_step_hyp_60256
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_step_hyp_18830
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with h_step_hyp_20908
  have h_le_hyp_1724 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_le_hyp_1830 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h_le_hyp_2542 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have val_fld_2864 : sc.T ≠ 0 := by positivity
    rw [h_step_hyp_18830, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_6722.2.2.2.1
  have h_le_hyp_3402 : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have h_eq_hyp_8004 : g₄ ≤ o := by
    rw [h_step_hyp_20908, h_step_hyp_18830]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
      _ ≤ sc.G := h_le_hyp_3402
      _ ≤ sc.G ^ 4 := le_self_pow₀ val_fld_2938 (by norm_num)
  have h_ne_zero_hyp_1776 : 0 ≤ √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) := mul_nonneg (by linarith) h_ne_zero_hyp_1776
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := h_le_hyp_7140.trans h_le_hyp_11510
  have h_le_hyp_15048 : (0 : ℝ) ≤ lo := by linarith
  have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048
  have h_le_hyp_13970 : 4 * lo ≤ k * σ' := by linarith
  have h_step_hyp_31534 : ∀ u, w.ConvexMeasureNs14 (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J (ν u) (h_step_hyp_12624 u) _ h_step_hyp_11636
  obtain ⟨h_step_hyp_60834, h_step_hyp_13900⟩ := hU c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 B' Z h_step_hyp_11636 v core_arithmetic_eq_lem_15176 lo.toNNReal
  let CombinatoricsGraphNs270 : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let core_arithmetic_eq_lem_17954 : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let mvpoly_poly_fld_6 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let ComplexAnalyticNs18 : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let h_step_hyp_2702 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.ConvexMeasureNs14 (CombinatoricsGraphNs270 u) (mvpoly_poly_fld_6 u) (ComplexAnalyticNs18 u) (h_step_hyp_2702 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [CombinatoricsGraphNs270, mvpoly_poly_fld_6, ComplexAnalyticNs18, h_step_hyp_2702] using h_step_hyp_13900
    | cast u => simpa [CombinatoricsGraphNs270, mvpoly_poly_fld_6, ComplexAnalyticNs18, h_step_hyp_2702] using h_step_hyp_31534 u
  have primeSpectrumIdealPrimeDef : ∀ u, 1 ≤ core_arithmetic_eq_lem_17954 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [core_arithmetic_eq_lem_17954, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, h_eq_hyp_3760]; exact_mod_cast h_le_hyp_3136
    | cast u => simpa [core_arithmetic_eq_lem_17954] using hσ1
  have hg1 : g₄ ≤ 1 := h_eq_hyp_8004.trans h_le_hyp_1830
  have h_card_lt_hyp : ∀ u, (core_arithmetic_eq_lem_17954 u : ℝ) * (mvpoly_poly_fld_6 u + h_step_hyp_2702 u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [core_arithmetic_eq_lem_17954, mvpoly_poly_fld_6, h_step_hyp_2702, Fin.snoc_last, h_eq_hyp_3760]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [core_arithmetic_eq_lem_17954, mvpoly_poly_fld_6, h_step_hyp_2702, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
      nlinarith
  have hzs : ∀ u, D.z u = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (core_arithmetic_eq_lem_17954 u • CombinatoricsGraphNs270 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [core_arithmetic_eq_lem_17954, CombinatoricsGraphNs270, Fin.snoc_last]; rw [h_step_hyp_33960, h_step_hyp_60834]
    | cast u => simp only [core_arithmetic_eq_lem_17954, CombinatoricsGraphNs270, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', h_step_hyp_44580, h_step_hyp_62674, hfin, h_step_hyp_1900, h_step_hyp_3732, h_step_hyp_26934⟩ :=
    ConvexMeasureNs2222.convex_measure_le_lem_2032 w D R h_le_hyp_866 CombinatoricsGraphNs270 core_arithmetic_eq_lem_17954 primeSpectrumIdealPrimeDef mvpoly_poly_fld_6 ComplexAnalyticNs18 h_step_hyp_2702 hXs h_card_lt_hyp hzs
  have hg' : ∀ u, D'.g u = convexMeasureDef_306 (ConvexMeasureNs1378.convexMeasureDef_14 ν v u) := by
    intro u
    rw [h_step_hyp_44580]
    induction u using Fin.lastCases with
    | last => rw [ConvexMeasureNs1378.prime_zmod_le_lem_2]; exact h_step_hyp_17800
    | cast u => rw [ConvexMeasureNs1378.convex_measure_eq_lem_4172]; exact h_eq_hyp_986 u
  have h_step_hyp_470 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := h_step_hyp_3732 u.castSucc; simpa [core_arithmetic_eq_lem_17954, CombinatoricsGraphNs270, h_step_hyp_2702] using this
  have h_step_hyp_40076 : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := h_step_hyp_3732 (Fin.last k); simpa [core_arithmetic_eq_lem_17954, CombinatoricsGraphNs270, h_step_hyp_2702, h_eq_hyp_3760] using this
  have prop_fld_1244 : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have h_eq_hyp_1278 : 0 ≤ (σ' : ℝ) * o := by positivity
  have h_log_le_hyp_998 : 0 ≤ lo * g₄ := by positivity
  have h_step_hyp_56812 := hM c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 lo hi hsupp hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hΘ J ν
    h_inj_hyp_180 hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ B' Z h_step_hyp_11636 s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D' (σ' * o + 4 + lo * g₄) prop_fld_1244
    (fun u => (h_step_hyp_470 u).trans (by linarith)) (h_step_hyp_40076.trans (by linarith))
  rw [← h_step_hyp_18830] at h_step_hyp_56812
  have h_step_hyp_16176 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu B' Z h_step_hyp_11636
  have h_le_hyp_15308 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ sumDef_196 sc.n st + o := by rw [h_step_hyp_18830]; exact (h_step_hyp_16176 s h_exp_le_hyp_142).1
  have h_step_hyp_40618 : ∀ u, norm_integral_eq_of_measurable_lem (X u) ^ 2 ≤ 2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_step_hyp_18830]; exact (h_step_hyp_16176 (ν u) (h_step_hyp_12624 u)).2.1
  have h_log_sum_le_hyp_4 : norm_integral_eq_of_measurable_lem X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl
    · exact (h_step_hyp_16176 s h_exp_le_hyp_142).2.2.1
    · exact (h_step_hyp_16176 s h_exp_le_hyp_142).2.2.2
  obtain ⟨hsq, -, hPl, h_log_hyp_64⟩ := ConvexMeasureNs1856.card_le_lem_382 (by omega : 1 ≤ c) h_closed_hyp_32 hsupp h_le_hyp_3136 hhi
  have h_finrank_hyp_70 : (Fintype.card σ : ℝ) ≤ sc.T := h_closed_hyp_32.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_sum_hyp_202 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_closed_hyp_32.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_log_eq_hyp_6 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_hyp_1454 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (h_log_hyp_64 α)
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
  have h_step_hyp_35912 : sc.T ^ 2 = sc.T * sc.T := by ring
  have h_step_hyp_26376 : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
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
  set PolyPrimeSpectrumFinrankStruct := √(2 * ∑ α, Real.log (Q α)) with h_eq_hyp_5768
  have h_le_hyp_7788 : 0 ≤ sumDef_196 sc.n st := by
    unfold sumDef_196 sumIntegralDef
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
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
  have h_le_hyp_7046 : PolyPrimeSpectrumFinrankStruct ≤ sc.T := by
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
  have h_le_hyp_4730 : norm_integral_eq_of_measurable_lem X₀ ≤ PolyPrimeSpectrumFinrankStruct := Real.le_sqrt_of_sq_le h_log_sum_le_hyp_4
  have h_le_hyp_10944 : IsMvpolyPolyLePred38 ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [h_le_hyp_1480, Real.sq_sqrt (by positivity)]
    rcases h_mem_hyp_3830 with h0 | ⟨h1, h_le_hyp_10286, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_le_hyp_6188 (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_le_hyp_10286
      linarith
  set h_eq_hyp_5010 := D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1) with h_step_hyp_57926
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : norm_integral_eq_of_measurable_lem h_eq_hyp_5010 ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4) + (lo * PolyPrimeSpectrumFinrankStruct + lo * g₄ + 4) := by
    refine (ConvexMeasureNs1120.sum_le_lem_944 D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm_integral_eq_of_measurable_lem (D'.z u.castSucc) ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4) := by
      calc ∑ u : Fin k, norm_integral_eq_of_measurable_lem (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * artinGaloisDef_1172) :=
            Finset.sum_le_sum fun u _ => ConvexMeasureNs1120.convex_measure_le_lem_3782 (h_step_hyp_470 u) (h_step_hyp_7194 u)
        _ = k * (σ' * artinGaloisDef_1172 + σ' * o + 4) := by simp; ring
    have h2 := ConvexMeasureNs1120.convex_measure_le_lem_3782 h_step_hyp_40076 h_le_hyp_4730
    rw [h_eq_hyp_3760] at h2
    linarith
  have h_le_hyp_4162 : lo ≤ k * σ' / 4 := by linarith
  have h_le_hyp_8294 : norm_integral_eq_of_measurable_lem h_eq_hyp_5010 ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    CoreArithmeticNs564.core_arithmetic_le_lem_3998 (by linarith) (by positivity) (by linarith) h_le_hyp_9854 (Real.sqrt_nonneg _) h_le_hyp_7046 h_le_hyp_1830 hg0 hg1 h_le_hyp_15048
      h_le_hyp_4162 hNF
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
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (h_log_hyp_444.trans h_le_hyp_9228)
  have h_card_le_hyp_258 : ∀ u, Real.log (1 + |((ConvexMeasureNs1378.convexMeasureDef_14 ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ConvexMeasureNs1378.prime_zmod_le_lem_2]; exact h_log_hyp_368 _ (by rcases core_arithmetic_eq_lem_15176 with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [ConvexMeasureNs1378.convex_measure_eq_lem_4172]; exact h_log_hyp_368 _ (h_step_hyp_12624 u)
  have hs' : ∀ u, s ≠ ConvexMeasureNs1378.convexMeasureDef_14 ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [ConvexMeasureNs1378.prime_zmod_le_lem_2]; exact artin_galois_eq_lem_4258
    | cast u => rw [ConvexMeasureNs1378.convex_measure_eq_lem_4172]; exact h_sum_hyp_34 u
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
    have h1 : D'.PolynomialRingsNs1248 ≤ (k + 1) * R := by
      unfold ConvexMeasureNs2026.Data2.PolynomialRingsNs1248
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [h_step_hyp_62674]; exact (h_le_hyp_866 u).le
        _ = (k + 1) * R := by simp
    have h2 : PolynomialRingsNs1248 ≤ ((k : ℝ) + 1) * R := by rw [h_step_hyp_48424]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) h_le_hyp_668 (Nat.cast_nonneg _) (by linarith))
  have h_sum_le_hyp_126 : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d (hfin u)
  have h_sum_hyp_326 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine CoreArithmeticNs564.core_arithmetic_le_lem_1276 (by linarith) (by positivity) (by positivity) h_le_hyp_4162 ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := h_step_hyp_1900 u.castSucc; simpa [core_arithmetic_eq_lem_17954, ComplexAnalyticNs18] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := h_step_hyp_1900 (Fin.last k); simpa [core_arithmetic_eq_lem_17954, ComplexAnalyticNs18, h_eq_hyp_3760] using this
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  have h_coeff_eq_hyp_48 : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    CoreArithmeticNs564.convex_measure_prop_of_matrix_sum_lem (by linarith) (by linarith) h_log_le_hyp_52 h_log_hyp_444 h_le_hyp_6862
  have hε := CoreArithmeticNs1554.core_arithmetic_prop_lem_2768 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (PolynomialRingsNs1248 := PolynomialRingsNs1248)
    (NF := norm_integral_eq_of_measurable_lem h_eq_hyp_5010) (S := S) (K := K) (Λ := sc.ω.Λ) (h_sum_hyp_298 := ∑ u, w.d.D (D'.z u)) (convex_measure_eq_lem_7126 := MatrixLinearNs.convex_measure_eq_lem_7126 w D' sc.T)
    (IsAbsSumIffPred2 := MatrixLinearNs.logPrimeSumDef_6 w D' sc.T) c₁ c hT h_step_hyp_47444 h_le_hyp_7140 (by positivity) h_le_hyp_10140 h_step_hyp_18830 h_step_hyp_53190 h_eq_hyp_1778 (convex_measure_eq_zero_lem_728 _) h_le_hyp_8294
    rfl rfl h_sum_le_hyp_126 h_sum_hyp_326 rfl rfl (by omega) hΛ h_coeff_eq_hyp_48
  have h_prod_hyp_16 := ConvexMeasureNs1044.matrix_linear_prop_of_log_abs_lem w sc.ω D' (ConvexMeasureNs1378.convexMeasureDef_14 ν v) hg' hfin h_card_le_hyp_258 s hs' (h_log_hyp_368 _ h_exp_le_hyp_142) h_step_hyp_56996 hyA h_le_hyp_1724
    hS hS' hK h_step_hyp_56812 hε
  rw [← h_step_hyp_48424, ← h_step_hyp_57926] at h_prod_hyp_16
  clear_value K S PolynomialRingsNs1248
  have hr : √(4 * PolynomialRingsNs1248 * K) ≤ o := by
    apply sqrt_le_lem_32 _ _ h_le_hyp_1724.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrt_le_lem_32 _ _ h_le_hyp_1724.le
      have : 0 ≤ PolynomialRingsNs1248 * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) h_eq_hyp_5010 ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := h_step_hyp_26934 ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [core_arithmetic_eq_lem_17954, h_step_hyp_2702, h_eq_hyp_3760] at h
    exact h.trans (le_of_eq (by ring))
  have hI : tensorLiouvilleDef_126 h_eq_hyp_5010 y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * norm_integral_eq_of_measurable_lem y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) y := by
    have h1 := abs_le_lem_896 y (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) h_eq_hyp_5010
    rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (convex_measure_eq_zero_lem_728 y)
    linarith
  have h_card_le_hyp_212 := CoreArithmeticNs3356.core_arithmetic_prop_lem_3416 (k := k) (σ' := σ') (Y := norm_integral_eq_of_measurable_lem y) (IsMvpolyPolyLePred38 := IsMvpolyPolyLePred38) (artinGaloisDef_1172 := artinGaloisDef_1172) (h_log_card_eq_hyp := h_log_card_eq_hyp)
    (MatrixLinearNs766 := PolyPrimeSpectrumFinrankStruct) (NF := norm_integral_eq_of_measurable_lem h_eq_hyp_5010) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) (g := g₄) (MatrixLinearNs1734 := sumDef_196 sc.n st)
    (Dg := sumDef_172 e sc.n st - lo * sumDef_504 e sc.n st) (I := tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) y) (I' := tensorLiouvilleDef_126 h_eq_hyp_5010 y)
    (r := √(4 * PolynomialRingsNs1248 * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    prop_fld_1940 h_le_hyp_1780 h_le_hyp_7140 hT h_le_hyp_1724.le h_le_hyp_1830 h_le_hyp_2542 (convex_measure_eq_zero_lem_728 _) h_le_hyp_13478 h_le_hyp_11108 (Real.sqrt_nonneg _) h_le_hyp_9854 (Real.sqrt_nonneg _) h_step_hyp_34626
    (Real.sqrt_nonneg _) h_le_hyp_7046 (h_mem_hyp_3830.imp id fun h => ⟨h.1, h.2.1⟩) h_le_hyp_10944 (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) h_ne_zero_hyp_1776 h_le_hyp_3136 hlh h_le_hyp_13970 rfl hg0 h_eq_hyp_8004 (convex_measure_eq_zero_lem_728 _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at h_prod_hyp_16; linarith) hI
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
