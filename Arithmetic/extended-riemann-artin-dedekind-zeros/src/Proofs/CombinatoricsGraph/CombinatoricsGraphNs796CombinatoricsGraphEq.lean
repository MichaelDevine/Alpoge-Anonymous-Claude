module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs796CombinatoricsGraphEqPart2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs796ExpEventuallyTendsto
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart3

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem combinatorics_graph_eq_lem_3424 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem combinatorics_graph_prop_of_log_card_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (core_arithmetic_eq_lem_15176 : 0 ≤ v)
    (h_le_hyp_120 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (h_step_hyp_43780 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (h_log_hyp : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q₀ α) (st α)) (y : ConvexMeasureNs1988 w (Box q)) {d : ℝ}
    (h : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) y d) :
    Le IsZmodZmodEqPred20 (tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (e.IsLogNeZeroPred v y) (d + ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : ConvexMeasureNs1988 w (Box q) := convex_measure_prop_lem_130 1 (e.convexMeasureDef_556 v) mvpoly_poly_eq_lem_20 with hP
  set u : ConvexMeasureNs1988 w (Box q) := tensorLiouvilleDef_10 (e.wittSubspaceDef_454 v) (e.core_arithmetic_prop_lem_1088 v) y with hu
  have val_fld_5668 : e.IsLogNeZeroPred v y = add u P := combinatorics_graph_eq_lem_3424 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_556 v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => e.convexMeasureDef_556 v (X o)))
    rw [combinatorics_graph_eq_lem_1638]
  have hL2 : e.IsLogNeZeroPred v y = add P u := by
    rw [val_fld_5668]
    exact combinatorics_graph_eq_lem_3424 fun X => convex_measure_eq_lem_5090 _ _
  have h1 := convex_measure_prop_lem_6 (convex_measure_eq_lem_6596 (convex_measure_eq_lem_4032 h (e.wittSubspaceDef_454 (q := Q₀) v)) (e.core_arithmetic_prop_lem_1088 (q := q) v)) P
  rw [← val_fld_5668] at h1
  have h2 := convex_measure_prop_lem_6 (convex_measure_eq_lem_4032 (card_eq_lem_94 e core_arithmetic_eq_lem_15176 h_le_hyp_120 h_step_hyp_43780 J) (e.wittSubspaceDef_454 (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := combinatorics_graph_eq_lem_1052 h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => IsZmodZmodEqPred20 p.1 p.2 ≠
      (e.wittSubspaceDef_454 v).symm (IsZmodEqZeroPred10 e v (e.wittSubspaceDef_454 v ((e.wittSubspaceDef_454 v).symm
        (IsZmodZmodEqPred20 (e.wittSubspaceDef_454 v p.1) (e.wittSubspaceDef_454 v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => IsZmodZmodEqPred20 p.1 p.2 ≠
        (e.wittSubspaceDef_454 v).symm (IsZmodEqZeroPred10 e v (e.wittSubspaceDef_454 v ((e.wittSubspaceDef_454 v).symm
          (IsZmodZmodEqPred20 (e.wittSubspaceDef_454 v p.1) (e.wittSubspaceDef_454 v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← core_arithmetic_eq_lem_17562 e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => IsZmodZmodEqPred20 p.1 p.2 ≠
        (e.wittSubspaceDef_454 v).symm (IsZmodEqZeroPred10 e v (e.wittSubspaceDef_454 v ((e.wittSubspaceDef_454 v).symm
          (IsZmodZmodEqPred20 (e.wittSubspaceDef_454 v p.1) (e.wittSubspaceDef_454 v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => card_abs_zmod_ne_lem (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have core_arithmetic_eq_lem_23628 := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at core_arithmetic_eq_lem_23628
      exact core_arithmetic_eq_lem_23628.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have h_le_hyp_8702 : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have h_card_le_hyp_366 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h_step_hyp_43780 (e.lo π)
    calc τ' ≤ ∑ h_step_hyp_26946 : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have core_arithmetic_eq_lem_23628 : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_step_hyp_43226
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_log_hyp α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := convex_measure_prop_lem_1650 (e.core_arithmetic_prop_lem_1088 (q := Q₀) v) (ConvexMeasureNs1482.card_eq_of_log_lem_6 hT hσ h_log_hyp J le_rfl)
  refine polynomial_rings_prop_lem_1776 (convex_measure_prop_of_bij_card_lem_4 (act' := fun a d => IsZmodZmodEqPred20 a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) h_le_hyp_8702 hτ1 (by convert hcard) hM) ?_
  exact artin_galois_le_lem_2828 hT.1 sc.polynomial_rings_lt_lem_40.le hT.2.2 sc.core_arithmetic_lt_lem_244.le sc.prop_fld_2020 hσ h_le_hyp_8702 h_card_le_hyp_366 hS0 hS

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796
