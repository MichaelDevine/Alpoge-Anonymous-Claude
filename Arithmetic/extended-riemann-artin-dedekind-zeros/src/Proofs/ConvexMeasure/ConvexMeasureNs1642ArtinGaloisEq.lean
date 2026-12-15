module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18
public import Proofs.ConvexMeasure.ConvexMeasureNs1218ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1402ConvexMeasurePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1402ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1402ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1642

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem artin_galois_eq_lem_5124 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    (hst : ∀ α, ConvexMeasureNs1910 sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (diff_on_diff_exists_lem_8 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : towerBound → ∀ α, ZMod (Q' α)) (A₁ A₂ : towerBound → ∀ α, ZMod (Q α)) (h₁ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₁))
    (h₂ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A₂)) {I I₁ : Finset CombinatoricsGraphNs16} (hd : Disjoint I I₁)
    (hI : DependsOn (mvpoly_poly_eq_lem_28 X A₁) (I : Set CombinatoricsGraphNs16)) (hI₁ : DependsOn A₂ (I₁ : Set CombinatoricsGraphNs16)) :
    sc.ω.ConvexMeasureNs2124 (ConvexMeasureNs1482.tendstoDef sc 5 / 2) fun P =>
      ∀ E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E →
        (∀ α, card_abs_prod_le_lem (fun o => E o α ≠ matrixLinearDef_666 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) →
        dist (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₁)) (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₂)) ≤
          Real.sqrt 2 * norm_integral_eq_of_measurable_lem (primeZmodDef_56 (w := w) P ρ₀ A₁) + 4 * ConvexMeasureNs1482.tendstoDef sc 3 := by
  have hP1 := ConvexMeasureNs1218.convex_measure_prop_of_log_card_lem_28 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ J hst hg hQ hQ' diff_on_diff_exists_lem_8 hnm X A₁ h₁
  have hP2 := ConvexMeasureNs1218.convex_measure_prop_of_log_card_lem_28 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 ρ₀ hρ J hst hg hQ hQ' diff_on_diff_exists_lem_8 hnm X A₂ h₂
  have hT := ConvexMeasureNs1402.convex_measure_le_lem_3500 mvpoly_poly_supp_mem_lem_114
    (ConvexMeasureNs1402.convex_measure_prop_of_log_card_lem_38 mvpoly_poly_supp_mem_lem_114 v ρ₀ hρ J diff_on_diff_exists_lem_8 hnm X A₁ h₁)
    (ConvexMeasureNs1402.convex_measure_prop_of_log_card_lem_38 mvpoly_poly_supp_mem_lem_114 v ρ₀ hρ J diff_on_diff_exists_lem_8 hnm X A₂ h₂)
  have h_step_hyp_34028 : ConvexMeasureNs1482.tendstoDef sc 5 / 8 + ConvexMeasureNs1482.tendstoDef sc 5 / 8 + ConvexMeasureNs1482.tendstoDef sc 5 / 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5 / 2 := by linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hP1 hP2) hT) h_step_hyp_34028 ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ E hE h_step_hyp_42726
  have d1 := h1 E hE h_step_hyp_42726
  have d2 := h2 E hE h_step_hyp_42726
  have coreArithmeticDef_1500 := ConvexMeasureNs1402.convex_measure_prop_of_prime_disjoint_lem (w := w) P ρ₀ X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_eq_hyp_534 : dist ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A₁))
      ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A₂)) ≤
      dist (primeZmodDef_56 (w := w) P ρ₀ A₁) (primeZmodDef_56 (w := w) P ρ₀ A₂) := by
    rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
    calc _ ≤ dist (primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v) (primeZmodDef_22 (w := w) P sc.n (IsZmodEqPred18 ρ₀ g) E v) +
          dist (primeZmodDef_56 (w := w) P ρ₀ A₁) (primeZmodDef_56 (w := w) P ρ₀ A₂) := convex_measure_eq_lem_7224 _ _ _ _
      _ = _ := by rw [dist_self, zero_add]
  have h4 := dist_triangle4 (w.A.primeDef_126 P (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₁)))
    ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A₁))
    ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A₂))
    (w.A.primeDef_126 P (zmodDef_268 v ρ₀ (IsZmodPropPred ρ₀ J) (mvpoly_poly_eq_lem_28 X A₂)))
  rw [dist_comm ((w.core P).convexMeasureDef_4 (primeZmodDef_22 P sc.n (IsZmodEqPred18 ρ₀ g) E v ⊞₂ primeZmodDef_56 P ρ₀ A₂))] at h4
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1642
