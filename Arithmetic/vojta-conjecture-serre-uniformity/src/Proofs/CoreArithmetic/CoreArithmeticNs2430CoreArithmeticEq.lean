import Proofs.CoreArithmetic.CoreArithmeticNs2430CoreArithmeticNs2942
import Proofs.WittSubspace.CoreArithmeticNs2430WittSubspaceMatrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CoreArithmeticNs2942

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem core_arithmetic_eq_lem_11992 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    sumDef_164 κ top bot (a + b) = sumDef_164 κ top bot a + sumDef_164 κ top bot b := by
  unfold sumDef_164
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Heights.mass_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem core_arithmetic_eq_lem_10506 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {ζ : SchemesCurvesNs758 W n}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → towerBound → ZMod (p ^ n)} {w : Matrix σ A (WittSubspaceNs46 p)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w (b₁ + b₂)) = tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b₁) + tensorLiouvilleDef_126 (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, hR.gram Z w a _ IsConvexMeasureExistsPred82 hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem integral_eq_lem_164 {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {ζ : SchemesCurvesNs758 W n}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → towerBound → ZMod (p ^ n)} {w : Matrix σ A (WittSubspaceNs46 p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : WittSubspaceNs46 p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : MatrixZmodStruct2 ξ κ Z w top bot N s a b₁ c₁) (h₂ : MatrixZmodStruct2 ξ κ Z w top bot N s a b₂ c₂) :
    tensorLiouvilleDef_126 c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Heights.matrixMatrixDef_4 σ n κ x y * b₂ y := by
  have hlim := (ConvexMeasureNs2026.ConvexMeasureNs1422.tendsto_eq_lem_522 c₁ c₂).comp
    (OnePoint.coe_injective (X := MatrixLinearNs370.AlgClosureLoc6 p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ IsConvexMeasureExistsPred82 (WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem_6 hinj _ hw)).symm

end CoreArithmeticNs2942

theorem core_arithmetic_eq_lem_21746 : CoreArithmeticNs2942 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ IsConvexMeasureExistsPred82 hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame (matrixMatrixDef_234 top bot x w) := fun x => WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem_6 hinj x hw
  have hip := CoreArithmeticNs2942.integral_eq_lem_164 hR IsConvexMeasureExistsPred82 hw hinj h₁ h₂
  have prod_prop_lem : ∀ t x, c₁.convex_measure_eq_lem_120 t = ξ Z (matrixMatrixDef_234 top bot x w) b₁ → c₂.convex_measure_eq_lem_120 t = ξ Z (matrixMatrixDef_234 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).convex_measure_eq_lem_120 t = ξ Z (matrixMatrixDef_234 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_4980 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ IsConvexMeasureExistsPred82 (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ IsConvexMeasureExistsPred82 (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prod_prop_lem _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂ using prod_prop_lem _ _ e₁ e₂
  · have matrix_linear_exists_lem_288 : Function.Injective fun v => zmodZmodDef_250 (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M,
        ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs (Finset.univ.map ⟨_, matrix_linear_exists_lem_288⟩)
          (Function.extend (fun v => zmodZmodDef_250 (N v : ZMod p))
            (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) fun _ => 0) c =
        ∑ v, c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) - c.matrix_linear_le_lem_12 := by
      intro c
      rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map]
      refine congrArg (· - c.matrix_linear_le_lem_12) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_46 _ y c) (matrix_linear_exists_lem_288.extend_apply _ (fun _ => 0) v)
    have hsup := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_2942 (Finset.univ.map ⟨_, matrix_linear_exists_lem_288⟩)
      (Function.extend (fun v => zmodZmodDef_250 (N v : ZMod p))
        (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [CoreArithmeticNs2942.core_arithmetic_eq_lem_11992, Finset.sum_congr rfl fun v _ => CoreArithmeticNs2942.core_arithmetic_eq_lem_10506 hR IsConvexMeasureExistsPred82 (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
