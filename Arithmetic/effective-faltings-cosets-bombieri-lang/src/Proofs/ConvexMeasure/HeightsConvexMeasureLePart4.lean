module

public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638
import Proofs.CoreArithmetic.CoreArithmeticNs2892SumLeMatrix

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem convex_measure_le_of_log_lem_6 (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_416) z (α γ : σ) w (𝔭 : CoreArithmeticNs226), α ≠ γ →
    R.ConvexMeasureNs52 Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.ConvexMeasureSitesNs2 R →
    IsConvexMeasureLePred8 (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ submoduleZmodSubmoduleDef, R.ConvexMeasureNs40 (𝔭.sum_eq_lem_32 (Z α) (Z γ)) submoduleZmodSubmoduleDef) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.sum_eq_lem_32 (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (norm_integral_eq_of_measurable_lem (S.K Z w) ^ 2 - (mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.matrixLinearDef_14.convexMeasureDef_398 𝔭 x (S.matrixLinearDef_14.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz h_step_hyp_14842 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    linarith [Real.log_nonneg matrix_eq_zero_lem_168]
  set m := mass_2 R.n S.κ (fun j => w (α, j)) - mass_2 R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendsto_eq_lem_298 (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * norm_integral_eq_of_measurable_lem (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, sum_ne_zero_of_abs_lem, core_arithmetic_le_lem_226⟩ := CoreArithmeticNs2892.matrix_linear_eq_lem_192 (S := S) hn coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz' h_step_hyp_14842 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) core_arithmetic_le_lem_226⟩

private theorem convex_measure_exists_lem_378 {x y z : S.A.M.F} (hx : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 x ρ) (hy : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 y ρ)
    (hz : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 z ρ) (v : Fin 3) : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem CoreArithmeticNs42.convexMeasureDef_462 {x : S.convexMeasureDef_686} {y} (h : S.CoreArithmeticNs42 y x) (i : ℕ) : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem convex_measure_le_lem_650 {x y z u v w : S.convexMeasureDef_686} {x' y' z' u' v' w'} (hx : S.CoreArithmeticNs42 x' x) (hy : S.CoreArithmeticNs42 y' y)
    (hz : S.CoreArithmeticNs42 z' z) (hu : S.CoreArithmeticNs42 u' u) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticNs42 v' v) (hw : S.CoreArithmeticNs42 w' w) (i : ℕ) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i ≤
      CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (x' i) / S.lam i + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y' i) / S.lam i + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (z' i) / S.lam i := by
  have IsSumZmodLePred8 := sum_le_of_inj_lem_18 S.A.mass inj_lt_lem_28 (S.convex_measure_exists_lem_378 (CoreArithmeticNs42.convexMeasureDef_462 S hx i) (CoreArithmeticNs42.convexMeasureDef_462 S hy i) (CoreArithmeticNs42.convexMeasureDef_462 S hz i))
    (S.convex_measure_exists_lem_378 (CoreArithmeticNs42.convexMeasureDef_462 S hu i) (CoreArithmeticNs42.convexMeasureDef_462 S core_arithmetic_eq_lem_15176 i) (CoreArithmeticNs42.convexMeasureDef_462 S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at IsSumZmodLePred8
  have det_eq_lem_342 := dist_triangle (S.det_eq_lem_342 (x' i) (y' i) (z' i)) (S.det_eq_lem_342 (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 det_eq_lem_342).trans IsSumZmodLePred8.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right IsSumZmodLePred8.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_eq_lem_242 {x y z : S.convexMeasureDef_686} {x' y' z'} (hx : S.CoreArithmeticNs42 x' x) (hy : S.CoreArithmeticNs42 y' y) (hz : S.CoreArithmeticNs42 z' z) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (tendstoDef_26 R.U fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((CoreArithmeticNs42.tendsto_eq_lem_524 hx).1.add (CoreArithmeticNs42.tendsto_eq_lem_524 hy).1).add (CoreArithmeticNs42.tendsto_eq_lem_524 hz).1
  refine tendsto_eq_lem_214 R.U (C := CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (Nat.cast_nonneg _))]
  exact (convex_measure_le_lem_650 hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem convex_measure_le_lem_3770 {x y z u v w : S.convexMeasureDef_686} {x' y' z' u' v' w'} (hx : S.CoreArithmeticNs42 x' x) (hy : S.CoreArithmeticNs42 y' y)
    (hz : S.CoreArithmeticNs42 z' z) (hu : S.CoreArithmeticNs42 u' u) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticNs42 v' v) (hw : S.CoreArithmeticNs42 w' w) :
    (tendstoDef_26 R.U fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i) -
      (tendstoDef_26 R.U fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_lem_242 hx hy hz).sub (tendsto_eq_lem_242 hu core_arithmetic_eq_lem_15176 hw))
    (((CoreArithmeticNs42.tendsto_eq_lem_554 hx hu).add (CoreArithmeticNs42.tendsto_eq_lem_554 hy core_arithmetic_eq_lem_15176)).add (CoreArithmeticNs42.tendsto_eq_lem_554 hz hw))
    fun i => (convex_measure_le_lem_650 hx hy hz hu core_arithmetic_eq_lem_15176 hw i).1

theorem tendsto_eq_lem_454 {x y z : S.X} {x' y' z'} (hx : S.CoreArithmeticNs42 x' x.1) (hy : S.CoreArithmeticNs42 y' y.1) (hz : S.CoreArithmeticNs42 z' z.1) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.CoreArithmeticNs3092 x y z)) := by
  have le := convex_measure_le_lem_3770 hx hy hz (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z)
  have ge := convex_measure_le_lem_3770 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [CoreArithmeticNs3092, le_antisymm ge le]
  exact tendsto_eq_lem_242 hx hy hz
theorem convex_measure_le_lem_3608 (x y z x' y' z' : S.X) : S.CoreArithmeticNs3092 x y z - S.CoreArithmeticNs3092 x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  convex_measure_le_lem_3770 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z) (S.prime_eq_lem_232 x') (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z')
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
