module
public import Proofs.MatrixLinear.FieldMatrixLinearEqPart3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f}
  {κ : Type} [Fintype κ]

theorem core_arithmetic_eq_lem_9054 (s t : ℝ) {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) :
    matrixLinearDef_270 h_ne_hyp_174 (s + t) A = matrixLinearDef_270 h_ne_hyp_174 s (matrixLinearDef_270 h_ne_hyp_174 t A) := by
  apply (h_ne_hyp_174.J κ).injective
  rw [matrix_linear_eq_lem_8652 hA, matrix_linear_eq_lem_8652 (matrix_linear_mem_lem_2304 hA t), matrix_linear_eq_lem_8652 hA, Closed2.core_arithmetic_eq_lem_15122 _ _ hA.1]

theorem core_arithmetic_iff_lem_236 {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) : matrixLinearDef_270 h_ne_hyp_174 0 A = A := by
  apply (h_ne_hyp_174.J κ).injective
  rw [matrix_linear_eq_lem_8652 hA, Closed2.convex_measure_mem_lem_46 hA.1]

theorem core_arithmetic_iff_lem_338 (r : ℝ) {A A' : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) (hA' : A' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ) :
    matrixLinearDef_270 h_ne_hyp_174 r A ≤ matrixLinearDef_270 h_ne_hyp_174 r A' ↔ A ≤ A' := by
  rw [← (h_ne_hyp_174.J κ).le_iff_le, matrix_linear_eq_lem_8652 hA, matrix_linear_eq_lem_8652 hA', Closed2.submodule_abs_le_lem_32 _ hA.1 hA'.1, (h_ne_hyp_174.J κ).le_iff_le]

theorem abs_ne_lem_64 (r : ℝ) : T.rel (B.u κ) (T.tensorPower r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).convex_measure_eq_lem_4098 hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.tensorPower r (B.u κ) := by
      have e : B.u κ = T.tensorPower (-r) (T.tensorPower r (B.u κ)) := by
        rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ B.core_arithmetic_mem_lem_318, neg_add_cancel, Closed2.convex_measure_mem_lem_46 B.core_arithmetic_mem_lem_318]
      calc B.u κ = T.tensorPower (-r) (T.tensorPower r (B.u κ)) := e
        _ ≤ T.tensorPower r (B.u κ) := T.polynomial_rings_le_lem_388 (-r) (by linarith) _ (T.submodule_lt_lem_10 r _ B.core_arithmetic_mem_lem_318)
    rw [T.convex_measure_eq_zero_lem_766 hle]
    exact ENNReal.zero_ne_top

theorem core_arithmetic_mem_lem_568 {A : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ} (hA : A ∈ matrixLinearDef_298 h_ne_hyp_174 B κ) (r : ℝ) : matrixLinearDef_270 h_ne_hyp_174 r A ∈ matrixLinearDef_298 h_ne_hyp_174 B κ := by
  refine ⟨matrix_linear_mem_lem_2304 hA.1 r, ?_⟩
  rw [matrix_linear_eq_lem_8652 hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨abs_ne_lem_64 r, ?_⟩)
    (T.convex_measure_le_lem_2974 _ (T.tensorPower r (B.u κ)) _)
  rw [Closed2.convex_measure_eq_lem_4098 r B.core_arithmetic_mem_lem_318 hA.1.1]
  exact hA.2

variable (h_ne_hyp_174 B) in
def coreArithmeticDef_716 (s : ℝ) (κ : Type) [Fintype κ] : matrixLinearDef_298 h_ne_hyp_174 B κ ≃o matrixLinearDef_298 h_ne_hyp_174 B κ where
  toFun A := ⟨matrixLinearDef_270 h_ne_hyp_174 (-s) A.1, core_arithmetic_mem_lem_568 A.2 _⟩
  invFun A := ⟨matrixLinearDef_270 h_ne_hyp_174 s A.1, core_arithmetic_mem_lem_568 A.2 _⟩
  left_inv A := Subtype.ext (by
    change matrixLinearDef_270 h_ne_hyp_174 s (matrixLinearDef_270 h_ne_hyp_174 (-s) A.1) = A.1
    rw [← core_arithmetic_eq_lem_9054 _ _ A.2.1, add_neg_cancel, core_arithmetic_iff_lem_236 A.2.1])
  right_inv A := Subtype.ext (by
    change matrixLinearDef_270 h_ne_hyp_174 (-s) (matrixLinearDef_270 h_ne_hyp_174 s A.1) = A.1
    rw [← core_arithmetic_eq_lem_9054 _ _ A.2.1, neg_add_cancel, core_arithmetic_iff_lem_236 A.2.1])
  map_rel_iff' {A A'} := by
    change matrixLinearDef_270 h_ne_hyp_174 (-s) A.1 ≤ matrixLinearDef_270 h_ne_hyp_174 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact core_arithmetic_iff_lem_338 _ A.2.1 A'.2.1

theorem core_arithmetic_eq_lem_10624 (s : ℝ) (A : matrixLinearDef_298 h_ne_hyp_174 B κ) : (coreArithmeticDef_716 h_ne_hyp_174 B s κ A).1 = matrixLinearDef_270 h_ne_hyp_174 (-s) A.1 := rfl

end CoreArithmeticNs994

end AnalyticZeroFree.Field
