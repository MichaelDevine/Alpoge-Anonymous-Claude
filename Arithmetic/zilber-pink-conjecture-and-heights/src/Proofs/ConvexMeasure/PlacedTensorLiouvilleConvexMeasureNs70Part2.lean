module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEq12Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoExpLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardEventually8Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace ConvexMeasureNs1342
variable {σ : ConvexMeasureNs1342} {m m' : ℕ → ℕ}
def ConvexMeasureNs70 (σ : ConvexMeasureNs1342) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem convex_measure_eventually_lem_150 (σ : ConvexMeasureNs1342) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.tendsto_eq_lem_376.eventually_ge_atTop 1
theorem ConvexMeasureNs70.mono (h : σ.ConvexMeasureNs70 m) (le : ∀ J, m' J ≤ m J) : σ.ConvexMeasureNs70 m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J matrix_eq_zero_lem_168 => le_trans (by gcongr; exact le J) matrix_eq_zero_lem_168⟩
theorem ConvexMeasureNs70.add (h : σ.ConvexMeasureNs70 m) (h' : σ.ConvexMeasureNs70 m') : σ.ConvexMeasureNs70 fun J => m J + m' J := by
  exact ConvexMeasureNs328.TensorLiouvilleNs118.add h h'
theorem ConvexMeasureNs70.sum_mem_lem_8 (h : σ.ConvexMeasureNs70 m) (k : ℕ) : σ.ConvexMeasureNs70 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J matrix_eq_zero_lem_168 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 (by positivity)
theorem tendsto_abs_eventually_lem_8 (σ : ConvexMeasureNs1342) : σ.ConvexMeasureNs70 fun _ => 1 := by
  exact ConvexMeasureNs328.tensor_liouville_eq_lem_348 σ 1
theorem ConvexMeasureNs70.tendsto_abs_eventually_lem (h : σ.ConvexMeasureNs70 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * coreArithmeticDef_2634 (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (ConvexMeasureNs644.tendsto_eq_lem_224 h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, ConvexMeasureNs328.convex_measure_le_lem_2518 σ] with J matrix_eq_zero_lem_168 pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact matrix_eq_zero_lem_168.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (combinatorics_graph_le_lem_294 _)))
theorem ConvexMeasureNs70.tendsto_eq_lem_224 (h : σ.ConvexMeasureNs70 m) : Tendsto (fun J => coreArithmeticDef_2634 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [ConvexMeasureNs328.TensorLiouvilleNs118.log_le_lem_942 h (half_pos hε), ConvexMeasureNs328.convex_measure_le_lem_2518 σ] with J matrix_eq_zero_lem_168 pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (combinatorics_graph_le_lem_294 _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end ConvexMeasureNs1342

namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342} {l : ConvexMeasureNs644 A σ} {S : ℕ → A.M.Sub Unit}

theorem convex_measure_iff_lem_348 {hS : ∀ J, A.ConvexMeasureNs104 (S J)} {ϑ : ℝ} :
    mvpolyPolyDef_12 ϑ (core_arithmetic_prop_lem_12 S hS) ≤ l ↔ Below σ S (fun J => IsExpLePred34 (σ.u J) ϑ • 1) l.S l.t := by
  exact matrix_iff_lem_78.trans (convex_measure_iff_lem_232 (S' := S) (t' := fun J => IsExpLePred34 (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real)
theorem matrix_tendsto_eq_lem_12 (h : l.ConvexMeasureFamilyNs) (hS : ∀ J, A.ConvexMeasureNs104 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.matrixDef_868 (matrix_linear_prop_lem_1388 (l.S J) (S J))
      (Matrix.fromCols (l.t J) (IsExpLePred34 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U l ⊔ R.C.tensorPower (-φ) (R.U (core_arithmetic_prop_lem_12 S hS))))) := by
  have lim := ((h.mono (convex_measure_le_lem_2706 l (mvpolyPolyDef_12 φ (core_arithmetic_prop_lem_12 S hS)))).U R).2.2
  have e : R.U (mvpolyPolyDef_12 φ (core_arithmetic_prop_lem_12 S hS)) = R.C.tensorPower (-φ) (R.U (core_arithmetic_prop_lem_12 S hS)) := R.prop_fld_1348 φ _
  rw [convex_measure_le_lem_1228 R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((convex_measure_eq_lem_1938 d J).trans ?_)
  refine convex_measure_eq_of_matrix_lem_10 d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (convex_measure_eq_lem_7706 (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl matrix_linear_iff_lem_1054
  · rintro k (a | u) <;> rfl
end ConvexMeasureNs644
end PlacedTensorLiouville
