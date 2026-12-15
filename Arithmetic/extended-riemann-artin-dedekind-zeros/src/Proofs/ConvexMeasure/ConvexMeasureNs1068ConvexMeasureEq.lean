module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1006ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1198AbsLe1790
public import Proofs.ConvexMeasure.ConvexMeasureNs1198ConvexMeasureEq
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1068

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_eq_lem_5836 : ConvexMeasureNs1198.IsConvexMeasureExistsPred48 := by
  obtain ⟨IsTensorLiouvilleLePred, hK⟩ := ConvexMeasureNs1006.convex_measure_prop_of_log_lem_14
  refine ⟨max IsTensorLiouvilleLePred 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 h_step_hyp_29902 h_step_hyp_19840 hY h_log_le_hyp_1162 h_step_hyp_58926 _h₁ _h₂
    _h₃ h_step_hyp_19704 J v B' Z h_step_hyp_11636
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg val_fld_2864.le _
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
      (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (ArtinGaloisNs1314 Φ β r) := by unfold ArtinGaloisNs1314; infer_instance
    have hsum : (∑ x : ArtinGaloisNs1314 Φ β r, sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)
        ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have h_step_hyp_29554 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.prop_fld_500
  have h_log_le_hyp_576 : Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_58926.trans hR.prop_fld_1702
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_step_hyp_26376 (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy val_fld_2864
      have h3 : 0 < sc.τ * Q := mul_pos sc.core_arithmetic_lt_lem_244 h_ne_zero_hyp_604
      linarith
  obtain ⟨val_fld_1388, h_step_hyp_40812⟩ := hK hN (hR.mono (le_max_left IsTensorLiouvilleLePred 4000)) h_log_le_hyp_1162 h_step_hyp_58926 J
  have hX : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs34.convex_measure_eq_lem_6780 _ h_step_hyp_11636
  have hl := ConvexMeasureNs1198.convex_measure_prop_of_card_lem_2 hN mvpoly_poly_supp_mem_lem_114 h_step_hyp_29554 J val_fld_1388 h_step_hyp_40812 h_le_hyp_8790 hQ' h_log_le_hyp_576 v _ hX
  have h_le_hyp_10326 : (1 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by
    have := ConvexMeasureNs1198.convex_measure_le_lem_466 hN
    unfold convexMeasureDef_276
    exact_mod_cast (by omega : 1 ≤ convexMeasureDef_68 β r + 2 * r)
  have h_lt_hyp_894 : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by linarith
  have hδ : (convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) / (convexMeasureDef_276 β r : ℝ) =
      ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ h_lt_hyp_894.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt h_step_hyp_29554
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
        norm_num
  have he1 : ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    have hpos : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg val_fld_2864.le _
    calc ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold ConvexMeasureNs1482.tendstoDef
          rw [Real.rpow_add val_fld_2864]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; rfl
  have h_step_hyp_21832 : ConvexMeasureNs1482.tendstoDef sc 5 / (convexMeasureDef_276 β r : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := div_le_self h_le_hyp_5278 h_le_hyp_10326
  linarith

theorem convex_measure_le_lem_2264 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 → Real.log MatrixLinearNs900 ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ (v : Fin 3) (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
        MatrixLinearNs1134 (fun o => (B' o, Z o)) →
          ∑ x : ArtinGaloisNs1314 Φ β r, AnalyticZeroFree.sumIntegralDef sc.n ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η) ≤
            norm_integral_eq_of_measurable_lem ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
                    (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ^ 2 + C * ConvexMeasureNs1482.tendstoDef sc 6 ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := ConvexMeasureNs1198.convex_measure_eq_lem_1534 convex_measure_eq_lem_5836
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ hN hR h_le_hyp_8790 hq₁ h_det_ne_zero_hyp_2 hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR h_le_hyp_8790 hq₁ h_det_ne_zero_hyp_2 hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs1068
