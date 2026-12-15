module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs3194
import Proofs.CoreArithmetic.CoreArithmeticNs3614ArtinGaloisNs144
import Proofs.CoreArithmetic.CoreArithmeticNs3614ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs3614CoreArithmetic8

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem core_arithmetic_le_of_log_card_lem (F : Flat) [Nonempty V] {D : ConvexMeasureNs2180 B} {ε γ₀ G Φ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (T : ConvexMeasureNs1988 B Z W V X)
    (T₀ : ConvexMeasureNs1988 B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → EuclideanPlaneR2) (hG : Flat.PolynomialRingsNs1990 (D.coreArithmeticDef_1124 y) ≤ G) (t : CoreArithmeticNs3194 D Z W)
    (hact : t.coreArithmeticDef_350 T ≠ 0)
    (hΦ : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost (T.tensorKronecker T₀) y D.node D.pos Φ fun b => integralDef_36 (D.mvpoly_poly_val_exists_lem b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.matrixLinearDef_886 i) :
    F.val (core_arithmetic_eq_lem_4396 (T₀.coreArithmeticDef_24 D.node) (Sum.elim y D.pos)) + F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 T) (D.coreArithmeticDef_1124 y)) ≤
      Φ + ∑ b, t.core_arithmetic_eq_lem_36 b + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), CoreArithmeticNs3614.IsCoreArithmeticEqPred1650 t T T₀ s H ≠ 0 →
      F.val (core_arithmetic_eq_lem_4396 (CoreArithmeticNs3614.IsCoreArithmeticEqPred1650 t T T₀ s H) (D.coreArithmeticDef_1124 y)) ≤
        Φ + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.core_arithmetic_eq_lem_36 b +
          ∑ i ∈ H, (integralDef_36 (D.pos '' {a | D.val_fld_1856 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using CoreArithmeticNs3614.log_card_sum_le_lem_70 t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.val_fld_816 i)⟩
      have := CoreArithmeticNs3614.log_card_abs_le_lem_16 t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, IsTensorLiouvillePropPred10⟩ := CoreArithmeticNs3614.log_card_sum_ne_zero_lem_6 t T T₀ hD F y h0 hact
  have core_arithmetic_eq_lem_7230 := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at core_arithmetic_eq_lem_7230
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
