module
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988Part3
import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370IncConvexMeasureNs1988
public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart15

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ConvexMeasureNs1968 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s ht hl
  have h : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by positivity
  refine coreArithmeticDef_804 (by change 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2; positivity) ?_ hl
  change (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2142 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ / 2 ≤ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ∧ √(absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s)) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h ht
  have h0 : 0 < (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ := by positivity
  have e : (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.core_arithmetic_le_lem_3084⟩⟩
  have := h.prop_fld_1486
  rw [e] at this ⊢
  nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2676 : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, 0 ≤ (1 + 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ∧
    (1 + 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ s.lam := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam := by linarith [h.convex_measure_le_lem_1784]
  have h₄ : 0 ≤ absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) := by linarith [h.prop_fld_1486, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) * lo (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam * absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.core_arithmetic_le_lem_3084, h.small]
    _ = s.lam := by ring
section PolynomialRingsNs2238
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants W n lam η)
end PolynomialRingsNs2238
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
