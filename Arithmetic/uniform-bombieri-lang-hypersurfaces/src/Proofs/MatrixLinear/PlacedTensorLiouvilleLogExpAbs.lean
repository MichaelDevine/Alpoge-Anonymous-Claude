module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs70
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleMatrixSumPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs644
open MatrixLinearNs110
variable {A : MatrixLinearNs110} {σ : ConvexMeasureNs1342}

theorem log_exp_abs_eq_lem {x : ℚ} (hx : x ≠ 0) (i : ℤ) :
    |((x ^ i : ℚ) : ℝ)| = Real.exp (i * Real.log |(x : ℝ)|) := by
  rw [← Real.log_zpow, Real.exp_log (zpow_pos (by positivity) i), Rat.cast_zpow, abs_zpow]

def IsMatrixLogExpLePred (x : ℚ) (r : ℕ) (a : ℝ) (N : ℚ) : Matrix (Fin (2 * r + 1)) Unit ℚ :=
  .of fun i _ => if ((i : ℕ) : ℤ) - r = max ⌈a⌉ (-r) then N * x ^ (-(((i : ℕ) : ℤ) - r)) else 0

theorem log_exp_abs_prop_lem {x : ℚ} (hx : 1 ≤ |x|) (r : ℕ) (a : ℝ) {N : ℚ} (hN : 0 < N) :
    IsAbsMatrixLePred (IsMatrixLogExpLePred x r a N) (Real.exp (Real.log N - a * Real.log |(x : ℝ)|)) := fun i _ => by
  have hx' : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast hx
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [IsMatrixLogExpLePred, Matrix.of_apply]
  split_ifs with h
  · rw [Rat.cast_mul, abs_mul, log_exp_abs_eq_lem (abs_pos.1 (one_pos.trans_le hx)), abs_of_pos hN',
      sub_eq_add_neg (Real.log N), Real.exp_add, Real.exp_log hN', ← neg_mul]
    gcongr
    · exact Real.log_nonneg hx'
    · rw [h, Int.cast_neg, neg_le_neg_iff]
      exact (Int.le_ceil a).trans (Int.cast_le.2 (le_max_left _ _))
  · simpa using (Real.exp_pos _).le

theorem matrix_linear_prop_lem_2130 {z : A.M.F} {r : ℕ} (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) {x : ℚ} (hx : x ≠ 0) (a : ℝ) (N : ℚ)
    {S : A.M.Sub Unit} (hS : S ≤ z.step a) :
    CoreArithmeticNs3616 (IsMatrixLogExpLePred x r a N) S (N • 1) (matrixDef_310 z r) (matrixDef_836 x r) := fun w hw => by
  have col : ∀ i, arithmeticAction A.M.W (IsMatrixLogExpLePred x r a N) w i = IsMatrixLogExpLePred x r a N i () • w () := fun i => by simp [matrix_sum_iff_lem_12]
  constructor
  · refine MatrixLinearNs2678.matrix_linear_iff_lem_502.2 fun i => ?_
    rw [col, IsMatrixLogExpLePred, Matrix.of_apply]
    split_ifs with h
    · have le : z.step a ≤ z.step (((i : ℕ) : ℝ) - r) := by
        have e : ((i : ℕ) : ℝ) - r = (max ⌈a⌉ (-r) : ℤ) := by exact_mod_cast h
        rcases max_choice ⌈a⌉ (-r) with h' | h' <;> rw [e, h']
        · exact (hz.1 a).le
        · exact_mod_cast hz.2.1.ge.trans' le_top
      exact Submodule.smul_mem _ _ (le (hS hw))
    · rw [zero_smul]
      exact Submodule.zero_mem _
  · rcases le_or_gt a r with h | h
    · have h' : ⌈a⌉ ≤ r := Int.ceil_le.2 (by exact_mod_cast h)
      let j : Fin (2 * r + 1) := ⟨(max ⌈a⌉ (-r) + r).toNat, by omega⟩
      have hj : ((j : ℕ) : ℤ) - r = max ⌈a⌉ (-r) := by simp only [j]; omega
      funext u
      rw [convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, matrix_sum_iff_lem_12, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), col, smul_smul, IsMatrixLogExpLePred,
        Matrix.of_apply, ite_eq_left hj, matrixDef_836, mul_left_comm, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, mul_one]
      · rfl
      · rw [col, IsMatrixLogExpLePred, Matrix.of_apply, ite_eq_right fun e => hi (Fin.ext (by omega)), zero_smul, _root_.smul_zero]
    · rw [MatrixLinearNs2678.submodule_iff_lem_2.1 ((hz.computable_exists_lem_38.high a h).le (hS hw)), map_zero, map_zero, map_zero]

variable {lam r : ℕ → ℕ} {c : ℕ} {z : ℕ → A.M.F} {x : ℕ → ℚ} {ξ : ℝ}

theorem tendsto_log_exp_eventually_lem (hl : σ.ConvexMeasureNs70 lam) (hr : ∀ J, r J ≤ c * lam J) : σ.ConvexMeasureNs70 fun J => 2 * r J + 1 :=
  (((hl.sum_mem_lem_8 c).mono hr).sum_mem_lem_8 2).add σ.tendsto_abs_eventually_lem_8

theorem exp_eventually_of_tendsto_log_lem (hr : ∀ J, r J ≤ c * lam J) (h₁ : ∀ J, 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    ∃ C : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), IsAbsMatrixLePred (matrixDef_836 (x J) (r J)) (Real.exp (C * σ.u J)) := by
  refine ⟨c * (ξ + 1), ?_⟩
  filter_upwards [hx.eventually_le_const (lt_add_one ξ), σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu k i
  have log : 0 ≤ Real.log |(x J : ℝ)| := Real.log_nonneg (by exact_mod_cast h₁ J)
  have le : ((((i : ℕ) : ℤ) - r J : ℤ) : ℝ) ≤ c * lam J := by
    have := i.2
    have := hr J
    exact_mod_cast (by omega : ((i : ℕ) : ℤ) - r J ≤ (c * lam J : ℕ))
  rw [matrixDef_836, log_exp_abs_eq_lem (abs_pos.1 (one_pos.trans_le (h₁ J))), Real.exp_le_exp]
  rw [div_le_iff₀ hu] at matrix_eq_zero_lem_168
  refine (mul_le_mul_of_nonneg_right le log).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 c.cast_nonneg

structure MatrixLinearNs2918 (σ : ConvexMeasureNs1342) (lam : ℕ → ℕ) (c : ℕ) (z : ℕ → A.M.F) (r : ℕ → ℕ) (x : ℕ → ℚ) (ξ : ℝ) : Prop where
  polynomial_rings_eq_lem_5214 : σ.ConvexMeasureNs70 lam
  fin : ∀ J, A.ConvexMeasureReductionNs2 (z J)
  int : ∀ J, ConvexMeasureNs2026.ConvexMeasureNs836 (z J) (r J)
  range : ∀ J, r J ≤ c * lam J
  one_le : ∀ J, 1 ≤ |x J|
  lim : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)

namespace MatrixLinearNs2918
variable (h : MatrixLinearNs2918 σ lam c z r x ξ)
def tensorLiouvilleDef : ConvexMeasureNs644 A σ :=
  ⟨fun J => 2 * r J + 1, fun J => matrixDef_310 (z J) (r J), fun J => matrixDef_836 (x J) (r J),
    fun J => convex_measure_ne_zero_lem_138 (h.fin J) _, tendsto_log_exp_eventually_lem h.polynomial_rings_eq_lem_5214 h.range, exp_eventually_of_tendsto_log_lem h.range h.one_le h.lim⟩

theorem matrix_linear_le_lem_626 (b : ℝ) {S : ℕ → A.M.Sub Unit} (hS : ∀ J, A.ConvexMeasureNs104 (S J))
    (le : ∀ J, S J ≤ (z J).step (b * lam J)) : mvpolyPolyDef_12 (ξ * b) (core_arithmetic_prop_lem_12 S hS) ≤ h.tensorLiouvilleDef := by
  refine convex_measure_iff_lem_348.2 ⟨fun J => IsMatrixLogExpLePred (x J) (r J) (b * lam J) (IsExpLePred34 (σ.u J) (ξ * b)), fun ε hε => ?_,
    .of_forall fun J => matrix_linear_prop_lem_2130 (h.int J) (abs_pos.1 (one_pos.trans_le (h.one_le J))) _ _ (le J)⟩
  have lim := (σ.tendsto_log_eq_lem_18 (ξ * b)).sub (h.lim.const_mul b)
  rw [mul_comm b ξ, sub_self] at lim
  filter_upwards [lim.eventually_le_const hε, σ.tendsto_log_eventually_lem_2] with J matrix_eq_zero_lem_168 hu k i
  refine (log_exp_abs_prop_lem (h.one_le J) _ _ (log_abs_le_lem_204 _ _) k i).trans (Real.exp_le_exp.2 ?_)
  rwa [← mul_div_assoc, ← sub_div, div_le_iff₀ hu, ← mul_assoc] at matrix_eq_zero_lem_168

theorem matrix_linear_le_lem_1046 : mvpolyPolyDef_12 (ξ * -c) o ≤ h.tensorLiouvilleDef :=
  h.matrix_linear_le_lem_626 (-c) _ fun J => ((h.int J).computable_exists_lem_38.low _ (by
    rw [neg_mul, neg_le_neg_iff]
    exact_mod_cast h.range J)).ge

theorem tendsto_log_abs_le_lem : h.tensorLiouvilleDef.ConvexMeasureFamilyNs := ⟨ξ * c, by simpa only [mul_neg] using h.matrix_linear_le_lem_1046⟩

theorem log_card_le_of_matrix_lem_8 {d : ConvexMeasureNs62 A} (R : (matrix_linear_ne_zero_lem_22 d σ).Real) {μ : ℝ}
    (hμ : Tendsto (fun J => (z J).integrable_integral_eq_of_tendsto_lem * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 μ)) :
    R.C.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (R.U h.tensorLiouvilleDef) ≤ μ := by
  obtain ⟨C, hC, h_step_hyp_31662⟩ := d.log_abs_le_lem_44
  have err : Tendsto (fun J => C * (r J : ℝ) ^ 2 * Real.log (2 * r J) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine ((h.polynomial_rings_eq_lem_5214.sum_mem_lem_8 c).mono h.range).tendsto_abs_eventually_lem (C := C) (.of_forall fun J => le_of_eq ?_)
    rw [show C * (r J : ℝ) ^ 2 * Real.log (2 * r J) = C * (r J * coreArithmeticDef_2634 (r J)) by rw [coreArithmeticDef_2634]; ring]
    exact abs_of_nonneg (mul_nonneg hC (mul_nonneg (r J).cast_nonneg (combinatorics_graph_le_lem_294 _)))
  refine le_of_tendsto_of_tendsto (h.tendsto_log_abs_le_lem.U R).2.2 (add_zero μ ▸ hμ.add err) ?_
  filter_upwards [σ.tendsto_log_eventually_lem_2] with J hu
  rw [← add_div]
  gcongr
  exact h_step_hyp_31662 _ _ _ (h.fin J) (h.int J) (h.one_le J)
end MatrixLinearNs2918

end ConvexMeasureNs644
end PlacedTensorLiouville
