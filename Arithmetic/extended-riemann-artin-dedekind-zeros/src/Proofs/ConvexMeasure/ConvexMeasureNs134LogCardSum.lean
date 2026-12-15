module

public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142
public import Proofs.ConvexMeasure.ConvexMeasureNs1182ArtinGaloisLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1182CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2110ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs134

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

theorem log_card_sum_eq_lem_12 {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem log_le_lem_1344 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ]
    [DecidableEq σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log val_fld_4070 (le_trans (le_mul_of_one_le_right val_fld_4070.le (one_le_pow₀ val_fld_5822)) (hC.prop_fld_278 α))

theorem convex_measure_le_lem_4142 {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496]
    [Fintype σ] [DecidableEq σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : ConvexMeasureNs1776 c sc g e st m l L q₀ N Q Hc)
    (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Γ : Type} {B' : towerBound → Box Q} {Z : towerBound → Box N} (h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z)) {V : towerBound → Γ}
    (hV : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 B' Z)) : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [convex_measure_eq_lem_5852 (h_step_hyp_11636.1.convex_measure_eq_lem_7476 hV)]
  refine ((log_card_sum_le_lem_82 h_step_hyp_11636.1 hV).trans_eq h_step_hyp_11636.H).trans ?_
  rw [log_card_sum_eq_lem_12]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_le_lem_1344 hC α
  linarith

theorem convex_measure_le_lem_3686 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 ≤ sumDef_196 sc.n st + (sc.T ^ c₁)⁻¹ ∧
      norm_integral_eq_of_measurable_lem ((zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y (mvpoly_poly_eq_lem_28 B' Z)) ^ 2 ≤
        2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e 0 Z) (IsZmodEqPred40 e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e 1 Z) (IsZmodEqPred40 e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.ConvexMeasureNs1182.zmod_le_lem_118 (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z h_step_hyp_11636
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ val_fld_5822 (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) val_fld_2864.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
  set matrixLinearDef_602 : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 with h_ne_zero_hyp_1870
  set X : towerBound → Box Q := fun o => IsZmodZmodEqPred20 (B' o) (Z o) with h_mem_hyp_2866
  have hX : MatrixLinearNs1134 X := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' Z) h_step_hyp_11636
  set Y : towerBound → Box Q := fun o => e.wittSubspaceDef_454 u (X o) with h_tot_deg_le_hyp_96
  have hY : MatrixLinearNs1134 Y := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) X hX
  have hU : ∀ α, MatrixLinearNs1134 fun o => Y o α := fun α => (convex_measure_iff_lem_316.mp hY).1 α
  have h_eq_hyp_4374 : (IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X = ArtinDedekindLSeries.ConvexMeasureNs1182.artin_galois_lt_of_sum_lem (Finset.univ : Finset σ).toList (fun α => (matrixLinearDef_602 α).Y (fun o => Y o α)) := rfl
  have hsq : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) ^ 2 = ∑ α, norm_integral_eq_of_measurable_lem ((matrixLinearDef_602 α).Y (fun o => Y o α)) ^ 2 := by
    rw [h_eq_hyp_4374, ArtinDedekindLSeries.ConvexMeasureNs1182.convex_measure_eq_lem_5742 hY _ (fun α => (matrixLinearDef_602 α).mean _ (hU α)) (fun α => (matrixLinearDef_602 α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) ^ 2 ≤ sumDef_196 sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, norm_integral_eq_of_measurable_lem ((matrixLinearDef_602 α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (sumIntegralDef sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = sumDef_196 sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ sumDef_196 sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 = ∑ α, Real.log (Q α) :=
    ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1856.log_sum_eq_lem_34 w B' Z h_step_hyp_11636
  have h_step_hyp_15458 : (zmodDef_364 e matrixLinearDef_602 u N).Y (mvpoly_poly_eq_lem_28 B' Z) =
      (IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' := rfl
  have h2 : norm_integral_eq_of_measurable_lem ((zmodDef_364 e matrixLinearDef_602 u N).Y (mvpoly_poly_eq_lem_28 B' Z)) ^ 2 ≤
      2 * sumDef_196 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [h_step_hyp_15458, one_smul]
    have ha := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X)
    have hb := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have hle : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
        norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
      have h := convex_measure_eq_lem_7224 ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') 0 0
      rw [convex_measure_eq_lem_2852] at h
      exact h
    have hs : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 ≤
        (norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) + norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')) ^ 2 :=
      pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hle 2
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e matrixLinearDef_602 u).Y X) - norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'))]
  have h_eq_hyp_9734 : ∀ v : ℤ, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')) (mvpoly_poly_eq_lem_28 B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have IsConvexMeasureExistsPred82 : Z o = Z o' := congrArg Prod.snd h
    show (IsZmodEqPred40 e v Z o, IsZmodEqPred40 e v B' o) = (IsZmodEqPred40 e v Z o', IsZmodEqPred40 e v B' o')
    unfold IsZmodEqPred40
    rw [hB, IsConvexMeasureExistsPred82]
  exact ⟨h1, h2, convex_measure_le_lem_4142 hC w h_step_hyp_11636 (h_eq_hyp_9734 0), convex_measure_le_lem_4142 hC w h_step_hyp_11636 (h_eq_hyp_9734 1)⟩

theorem card_le_lem_180 {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, ConvexMeasureNs1910 m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : sumDef_196 n st ≤ Fintype.card σ * m := by
  have artin_galois_eq_lem_6348 : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with h_eq_hyp_1618
    have h_exp_hyp_76 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have polynomial_rings_lt_lem_106 : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_exp_hyp_76,
            integral_inv_of_pos hlo (hlo.trans_le h_exp_hyp_76)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le h_exp_hyp_76) hlo)
      _ ≤ 1 := by
          have h_eq_hyp_1574 : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have deriv_eq_lem_426 : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, sumIntegralDef n (st α) (st α) ≤ m := by
    intro α
    unfold sumIntegralDef
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact artin_galois_eq_lem_6348 α j
          · rw [deriv_eq_lem_426 α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold sumDef_196
  calc ∑ α, sumIntegralDef n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem convex_measure_le_lem_2054 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B') =
          lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B')) ∧
        w.ConvexMeasureNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z h_step_hyp_11636 v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hR.2.2.2.1
  have h_le_hyp_6448 : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_le_hyp_2972) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.1 h_step_hyp_11636
  have hgV : IsConvexMeasureEqPred184 (IsZmodEqPred40 e v Z) Z := fun o o' h => by
    show IsZmodEqPred40 e v Z o = IsZmodEqPred40 e v Z o'
    unfold IsZmodEqPred40
    rw [h]
  have h_step_hyp_14818 : IsConvexMeasureEqPred184 (IsZmodEqPred40 e v B') B' := fun o o' h => by
    show IsZmodEqPred40 e v B' o = IsZmodEqPred40 e v B' o'
    unfold IsZmodEqPred40
    rw [h]
  have h_cont_hyp_40 : IsConvexMeasureEqPred184 (IsZmodEqPred40 e v Z) (mvpoly_poly_eq_lem_28 B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have h_step_hyp_8180 : IsConvexMeasureEqPred184 (IsZmodEqPred40 e v B') (mvpoly_poly_eq_lem_28 B' Z) := fun o o' h => h_step_hyp_14818 o o' (congrArg Prod.fst h)
  have hind : Indep (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B') := h_step_hyp_26658.symm.mono hgV h_step_hyp_14818
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_sum_hyp_250 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have h_le_hyp_3870 : H (mvpoly_poly_eq_lem_28 B' Z) ≤ sc.T ^ 2 := by
    rw [h_step_hyp_11636.H, log_card_sum_eq_lem_12]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_le_lem_1344 hC α
    linarith
  have hA := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110.convex_measure_eq_lem_3004 w (IsZmodEqPred40 e v Z) (IsZmodEqPred40 e v B') (h_step_hyp_11636.1.convex_measure_eq_lem_7476 h_cont_hyp_40)
    (h_step_hyp_11636.1.convex_measure_eq_lem_7476 h_step_hyp_8180) hind hT h_le_hyp_6448 ((log_card_sum_le_lem_82 h_step_hyp_11636.1 h_cont_hyp_40).trans h_le_hyp_3870) ((log_card_sum_le_lem_82 h_step_hyp_11636.1 h_step_hyp_8180).trans h_le_hyp_3870) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.polynomial_rings_le_lem_1844]) 3)
  refine ⟨?_, hA.2⟩
  rw [(convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) hind).1, convex_measure_eq_lem_5054]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs134
