module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs792MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

private theorem convex_measure_eq_lem_2532 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem convex_measure_prop_lem_226 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ}
    (h : PolynomialRingsNs52.MatrixLinearExpansionNs y y' e) (c : ℝ≥0) : PolynomialRingsNs52.MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c y) (ConvexMeasureNs1988.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem convex_measure_prop_lem_328 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : ConvexMeasureNs1988 w Γ} {e : ℝ}
    (h : PolynomialRingsNs52.MatrixLinearExpansionNs y y' e) (c : ℝ≥0) (φ : Γ → Θ) : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.convex_measure_prop_lem_130 c φ y) (PolynomialRingsNs52.convex_measure_prop_lem_130 c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o))
    (y'.Y X ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ≤ e
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem convex_measure_eq_of_inj_lem_14 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → ConvexMeasureNs1988 w Γ) :
    PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R (fun v => ConvexMeasureNs1988.smul ρ (y v)) = ConvexMeasureNs1988.smul ρ (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt (t * ρ) R y) := by
  apply convex_measure_eq_lem_2532
  funext X
  have hd : PolynomialRingsNs52.injDef_34 hν t R (fun v => ConvexMeasureNs1988.smul ρ (y v)) X = PolynomialRingsNs52.injDef_34 hν (t * ρ) R y X := by
    simp only [PolynomialRingsNs52.injDef_34, ConvexMeasureNs1988.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((PolynomialRingsNs52.injDef_34 hν t R (fun v => ConvexMeasureNs1988.smul ρ (y v)) X).matrixLinearDef_38.convex_measure_eq_lem_120
      ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((PolynomialRingsNs52.injDef_34 hν (t * ρ) R y X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem convex_measure_exists_lem_410 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : Node2 → ConvexMeasureNs1988 w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (ConvexMeasureNs1988.coreArithmeticDef_2316 ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (PolynomialRingsNs52.card_prop_lem_8 (5 * ρ) (convexMeasureDef_876 ϖ R z)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * ρ)) (C * δ + ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ prop_fld_1586 ϖ R h_step_hyp_49914 h_le_hyp_3638 h_le_hyp_11810 Γ Δ _ _ act z ρ δ hz hδ h_le_hyp_1090 o ho h_le_hyp_14604 h_mem_hyp_2100 h_step_hyp_46990
  obtain ⟨R₀, hF⟩ := h_step_hyp_46990
  have h_ne_zero_hyp_1776 : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos h_step_hyp_49914
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i)))
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (hz (injAbsDef_2 i)) (mvpolyPolyDef_574 (injAbsDef_2 i))) ?_
    have : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) ≤ 4 := by
      cases h : injAbsDef_2 i <;> simp [mvpolyPolyDef_574]
      norm_num
    nlinarith
  have h2 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) h_ne_zero_hyp_1776 (R := R) (R' := R₀) h1
    (fun i => h_mem_hyp_2100 (injAbsDef_2 i)) (fun i => hF (injAbsDef_2 i))
  have h3 : Le act (convexMeasureDef_876 ϖ R z) (ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R₀
      fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [convexMeasureDef_876]
    convert PolynomialRingsNs52.convex_measure_eq_lem_1682 h2 3 using 1
    push_cast
    ring
  have h4 : PolynomialRingsNs52.MatrixLinearExpansionNs (ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R₀
      fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)))
      (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have complexAnalyticDef_58 : (fun i : Fin 3 => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 0))
          = fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) := by
        funext i
        apply convex_measure_eq_lem_2532
        funext X
        show mvpolyPolyDef_574 (injAbsDef_2 i) • (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (0 : w.A.M.F)
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
      have tensor_liouville_eq_lem : ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * 0) = ConvexMeasureNs1988.smul 3 (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (10 * 0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
      rw [complexAnalyticDef_58, tensor_liouville_eq_lem]
      have h_step_hyp_21172 : PolynomialRingsNs52.WittSubspaceNs982 (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (injAbsDef_2 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, dist_self]
        exact ho
      have hc := PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_ne_zero_hyp_1776 (R := R₀) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) h_step_hyp_21172
      refine ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.artin_galois_subset_lem_36 (convex_measure_prop_lem_226 hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have h_lt_hyp_894 : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ))
          = fun i => ConvexMeasureNs1988.smul ρ (PolynomialRingsNs52.convex_measure_prop_lem_130 (n i : ℝ≥0) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)) := by
        funext i
        apply convex_measure_eq_lem_2532
        funext X
        show mvpolyPolyDef_574 (injAbsDef_2 i) • ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))
        rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, mvpolyPolyDef_574, injAbsDef_2, mul_comm]
      rw [el, convex_measure_eq_of_inj_lem_14 inj_eq_lem_582 (1, 0) ϖ R₀ h_lt_hyp_894]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos h_ne_zero_hyp_1776 hρ
      have h_eq_hyp_7222 : (0 : ℝ) < ϖ := h_ne_zero_hyp_1776
      have hz : PolynomialRingsNs52.WittSubspaceNs982 (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (injAbsDef_2 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, dist_self]
        positivity
      have h_step_hyp_12176 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (PolynomialRingsNs52.convex_measure_prop_lem_130 (n v : ℝ≥0) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (injAbsDef_2 v) X hX
        have mvpolyPolyMvpolyDef_202 : (PolynomialRingsNs52.convex_measure_prop_lem_130 (n v : ℝ≥0) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)).Y X
            = ρ⁻¹ • (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 v)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : ConvexMeasureNs1988 w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ h_lt_hyp_894, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [mvpolyPolyMvpolyDef_202, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have val_fld_1424 : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (injAbsDef_2 0) X hX
        have mvpolyPolyMvpolyDef_202 : (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 0)) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (4 * ρ)⁻¹ • mvpolyPolyDef_574 (injAbsDef_2 0) • ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [injAbsDef_2, mvpolyPolyDef_574, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [mvpolyPolyMvpolyDef_202, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := CoreArithmeticNs32.convex_measure_prop_of_inj_lem_24 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) ht n (fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ))
        (fun _ => hz) h_step_hyp_12176 val_fld_1424
      have hC := PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) ht (R := R₀) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) hz
      have hD := convex_measure_prop_lem_328 hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_3854 hB hD
      have hG := convex_measure_prop_lem_226 (convex_measure_prop_lem_226 hE ρ) 3
      have measurableDef_2 : ConvexMeasureNs1988.smul 3 (ConvexMeasureNs1988.smul ρ (PolynomialRingsNs52.convex_measure_prop_lem_130 (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)))
          = ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * ρ) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))
          = (10 * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
        rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [measurableDef_2] at hG
      refine ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.artin_galois_subset_lem_36 hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have complexAnalyticDef_42 : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [complexAnalyticDef_42, e2]
      nlinarith
  have h5 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h3 h4
  have core_arithmetic_eq_lem_23628 := PolynomialRingsNs52.convex_measure_prop_lem_1688 h5 (5 * ρ)
  have h7 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 (5 * ρ) (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * ρ)))
      (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := ArtinDedekindLSeries.Filter.ConvexMeasureNs638.convex_measure_prop_lem_568 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 0) 0
      have matrix_linear_eq_lem_13958 : ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * 0) =
          PolynomialRingsNs52.add (ConvexMeasureNs1988.smul 0 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 0)) (ConvexMeasureNs1988.coreArithmeticDef_2316 0) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (10 * 0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (0 : ℝ≥0) • (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
        simp
      have artin_galois_le_lem_2990 : ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (5 * 0) = ConvexMeasureNs1988.smul 0 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) 0) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (5 * 0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (0 : ℝ≥0) • (0 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
        simp
      rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, mul_zero]
      exact key
    · have key := ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_prop_lem_286 (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)
      have matrix_linear_eq_lem_13958 : ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (10 * ρ) = PolynomialRingsNs52.convex_measure_prop_lem_130 (10 * ρ) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (10 * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (X o))
        simp
      have artin_galois_le_lem_2990 : ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (5 * ρ) = PolynomialRingsNs52.convex_measure_prop_lem_130 (10 * ρ - 5 * ρ) id (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ) := by
        apply convex_measure_eq_lem_2532
        funext X
        show (5 * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]
      exact key
  have h_dvd_hyp_98 := PolynomialRingsNs52.convex_measure_prop_lem_1752 core_arithmetic_eq_lem_23628 h7
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_dvd_hyp_98 ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_le_hyp_8786.polynomial_rings_exists_lem_300.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have h_dvd_hyp_98 : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have h_eq_hyp_32 : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) val_fld_2864.le]
    exact h_dvd_hyp_98.trans (h_eq_hyp_32.trans hT)
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have key : 9160 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [div_le_iff₀ val_fld_2864, ← Real.rpow_add_one val_fld_2864.ne']
    linarith
  have h_step_hyp_1904 : o ≤ 1 / sc.T := by rw [le_div_iff₀ val_fld_2864]; linarith
  have h_irred_hyp : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le val_fld_2864 h_le_hyp_1090
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have matrix_linear_eq_lem_9940 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, matrix_linear_eq_lem_9940]
  rw [e1] at key
  push_cast
  linarith

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_1172 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (ConvexMeasureNs1988.coreArithmeticDef_2316 (Γ := Δ) ρ') δ := by
  have h2 := PolynomialRingsNs52.convex_measure_prop_lem_6 h (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) (ρ' - ρ))
  have he : PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Δ) ρ) (ConvexMeasureNs1988.coreArithmeticDef_2316 (ρ' - ρ)) = ConvexMeasureNs1988.coreArithmeticDef_2316 ρ' := by
    apply convex_measure_eq_lem_2532
    funext X
    show ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X ⊞₂ (ρ' - ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = ρ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
    rw [CoreArithmeticNs3666.convex_measure_mem_lem_142, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end ArtinDedekindLSeries.Filter
