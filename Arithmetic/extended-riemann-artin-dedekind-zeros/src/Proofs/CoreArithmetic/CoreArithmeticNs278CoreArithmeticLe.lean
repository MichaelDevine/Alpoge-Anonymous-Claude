module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphPairNsActionConvexMeasureEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs278

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem core_arithmetic_le_lem_592 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PolynomialRingsNs34.ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (ζ : ∀ α, ZmodLogZmodStruct w sc (N α) (st α)), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    ∀ {v : ℤ} {Hn J₀ ϖ : ℝ}, 0 ≤ v → (v : ℝ) ≤ Hn → Hn ≤ H → 4 ≤ J₀ →
      (∀ π, Hn * J₀ * N (e.lo π) ≤ N (e.up π)) → ϖ ^ 2 = 10 * Real.log J₀ / J₀ → 0 ≤ ϖ →
      MatrixLinearExpansionNs (e.IsLogNeZeroPred v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) v N)
        (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := by
  obtain ⟨c₀, hc₀⟩ := PolynomialRingsNs34.convex_measure_le_lem_3980 hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG σ Pl h_step_hyp_49496 _ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J ζ _ v Hn J₀ ϖ core_arithmetic_eq_lem_15176 h_mem_hyp_70 h_le_hyp_10888 hJ₀ val_fld_2332 hϖ h_ne_zero_hyp_1776
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have habs : ((|v| : ℤ) : ℝ) = (v : ℝ) := by rw [abs_of_nonneg core_arithmetic_eq_lem_15176]
  have h_eq_hyp_636 := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J v
    (by simp only [Int.cast_abs] at habs ⊢; rw [habs]; linarith) ζ J₀ (by linarith) (by
      intro π
      have h1 := val_fld_2332 π
      have hN : (0 : ℝ) ≤ (N (e.lo π) : ℝ) := Nat.cast_nonneg _
      simp only [Int.cast_abs] at habs ⊢
      rw [habs, mul_one]
      have : (v : ℝ) * J₀ * N (e.lo π) ≤ Hn * J₀ * N (e.lo π) := by
        apply mul_le_mul_of_nonneg_right _ hN
        exact mul_le_mul_of_nonneg_right h_mem_hyp_70 (by linarith)
      linarith)
  have h_irred_hyp : √(10 * Real.log J₀ / J₀) = ϖ := by
    rw [← hϖ, Real.sqrt_sq h_ne_zero_hyp_1776]
  rw [h_irred_hyp] at h_eq_hyp_636
  have hcard : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    rw [← h]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card h_step_hyp_49496) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card Pl) : (0 : ℝ) ≤ _)]
  intro X hX
  have hw := h_eq_hyp_636 X hX
  have h_mem_hyp_2062 : PlacedTensorLiouville.MatrixLinearNs370.H (fun o => e.convexMeasureDef_556 v (X o)) ≤ Fintype.card Pl * (10 * Real.log J₀ / J₀) :=
    CombinatoricsGraphPairNs.log_card_le_lem_130 e core_arithmetic_eq_lem_15176 h_mem_hyp_70 (by linarith) X hX val_fld_2332
  have hloc : Loc (fun o => e.convexMeasureDef_556 v (X o)) := hX.1.comp fun x => e.convexMeasureDef_556 v x
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o)) ^ 2 ≤ (ϖ * √(Fintype.card σ)) ^ 2 := by
    rw [convex_measure_eq_lem_5852 hloc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hϖ, mul_comm]
    exact h_mem_hyp_2062.trans (mul_le_mul_of_nonneg_right hcard (by rw [← hϖ]; positivity))
  have h_le_hyp_14472 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o)) ≤ ϖ * √(Fintype.card σ) :=
    (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h_step_hyp_16176
  have val_fld_5684 : dist ((e.IsLogNeZeroPred v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X)
      ((PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) v).Y X) ≤ ϖ * √(Fintype.card σ) := by
    change dist ((PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) v).Y X ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => e.convexMeasureDef_556 v (X o)) _ ≤ _
    rw [dist_comm, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3588, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_one, one_mul]
    exact h_le_hyp_14472
  have hs : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have h_step_hyp_53286 : 10 / sc.T ≤ 20 / sc.T := by
    apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
  calc dist ((e.IsLogNeZeroPred v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X)
        ((PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) v N).Y X)
      ≤ dist ((e.IsLogNeZeroPred v (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X)
          ((PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) v).Y X) +
        dist ((PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (ζ α).toConvexMeasureNs1988) v).Y X)
          ((PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) v N).Y X) := dist_triangle _ _ _
    _ ≤ ϖ * √(Fintype.card σ) + √(Fintype.card σ) * (5 * ϖ + 10 / sc.T) := by
        rw [dist_comm ((PolynomialRingsNs34.IsZmodZmodEqPred6 e _ v).Y X)]
        exact add_le_add val_fld_5684 hw
    _ ≤ 9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T := by
        have h1 : √(Fintype.card σ : ℝ) * (10 / sc.T) ≤ √(Fintype.card σ : ℝ) * (20 / sc.T) :=
          mul_le_mul_of_nonneg_left h_step_hyp_53286 hs
        have h2 : 0 ≤ ϖ * √(Fintype.card σ : ℝ) := mul_nonneg h_ne_zero_hyp_1776 hs
        have e1 : 20 * Real.sqrt (Fintype.card σ) / sc.T = √(Fintype.card σ : ℝ) * (20 / sc.T) := by ring
        rw [e1]
        nlinarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs278
