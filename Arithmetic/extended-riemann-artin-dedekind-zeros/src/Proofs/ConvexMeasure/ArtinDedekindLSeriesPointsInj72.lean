module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs362MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs362ConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

section Points

variable {k : ℕ}

def injDef_72 {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) : ConvexMeasureNs2026.Data2 w.A.M k :=
  matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν) y R hy

theorem convex_measure_eq_of_inj_lem_10 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) {A : towerBound → Γ} {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v) R) (hy' : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y' v) R')
    (hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, ConvexMeasureConeNs2 A (y v)) (hX : ∀ v, ConvexMeasureConeNs2 X (y' v)) :
    dist ((injDef_72 hν (fun v => y v ⊞₂ y' v) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((injDef_72 hν y R hy).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (injDef_72 hν y' R' hy').matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  ConvexMeasureNs362.convex_measure_eq_of_inj_lem_6 hν matrix_linear_exists_lem_288 h_log_hyp_334 hy hy' hs hA hX

end Points

section h_step_hyp_44698

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem convex_measure_eq_of_inj_lem_52 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : ConvexMeasureNs1988 w Γ) {o : ℝ} (hR : WittSubspaceNs982 y (R / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  ConvexMeasureNs362.convex_measure_eq_of_inj_lem_34 hν matrix_linear_exists_lem_288 hk ht y hR

theorem convex_measure_prop_of_inj_lem_2 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_eq_hyp_1778 : R ≤ R') (z : Fin k → ConvexMeasureNs1988 w Γ) {o : ℝ}
    (hz : ∀ v, WittSubspaceNs982 (z v) (R / t) o) : MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z) (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' z) (4 * o + 4 / t) :=
  ConvexMeasureNs362.convex_measure_prop_of_inj_lem_8 hν matrix_linear_exists_lem_288 hk ht h_eq_hyp_1778 z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem card_eq_of_inj_lem {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (h_eq_hyp_1778 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, ConvexMeasureNs1988 w (Γ' α)) {o : ℝ} (hz : ∀ v α, WittSubspaceNs982 (z v α) (R' / t) o) :
    MatrixLinearExpansionNs (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => ConvexMeasureNs1988.coreArithmeticDef_34 (z v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  ConvexMeasureNs362.convex_measure_eq_of_inj_card_lem hν matrix_linear_exists_lem_288 hk ht h_eq_hyp_1778 z hz

end h_step_hyp_44698

end PolynomialRingsNs52

end ArtinDedekindLSeries
