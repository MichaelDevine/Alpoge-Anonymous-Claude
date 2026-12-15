module
public import Proofs.MatrixLinear.HeightsMatrixLinearNs1638Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2892SumLeMatrixPart2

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
      𝔭.depth R * (norm_integral_eq_of_measurable_lem (S.K Z w) ^ 2 - (mass_2 R.n S.κ (fun j => w (α, j)) -
          mass_2 R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.matrixLinearDef_14.convexMeasureDef_398 𝔭 x (S.matrixLinearDef_14.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz h_step_hyp_14842 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    linarith [Real.log_nonneg matrix_eq_zero_lem_168]
  have e2 : (0 : ℝ) < ε / 2 := half_pos hε
  have inv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
  have sq : Tendsto (fun k : ℕ => √(2 * (mass_2 R.n S.κ (fun j => w (α, j)) -
      mass_2 R.n S.κ fun j => w (γ, j))
      / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (2 * (mass_2 R.n S.κ (fun j => w (α, j)) -
      mass_2 R.n S.κ fun j => w (γ, j)))).sqrt
  have matrixLinearDef_510 : Tendsto (fun k : ℕ => 𝔭.depth R * ((mass_2 R.n S.κ (fun j => w (α, j)) -
      mass_2 R.n S.κ fun j => w (γ, j)) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (inv.const_mul (mass_2 R.n S.κ (fun j => w (α, j)) -
      mass_2 R.n S.κ fun j => w (γ, j))).const_mul (𝔭.depth R)
  obtain ⟨k, hk₁, hk₂⟩ := ((sq.eventually (gt_mem_nhds e2)).and (matrixLinearDef_510.eventually (gt_mem_nhds
      e2))).exists
  have IsMatrixLinearExistsPred212 : Tendsto (fun a => dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w))) atTop (𝓝 0) := by
    simpa [dist_comm] using (S.tendsto_eq_lem_298 (S.K Z w)).dist (tendsto_const_nhds (x := S.K Z w))
  have tl' : Tendsto (fun a => 𝔭.depth R * (((k : ℝ) + 3) * dist (S.K Z w) (S.convex_measure_le_lem_8 a (S.K Z w)) *
      norm_integral_eq_of_measurable_lem (S.K Z w))) atTop (𝓝 0) := by
    simpa using ((IsMatrixLinearExistsPred212.const_mul ((k : ℝ) + 3)).mul_const (norm_integral_eq_of_measurable_lem (S.K Z w))).const_mul (𝔭.depth R)
  obtain ⟨a, ha₁, ha₂⟩ := ((IsMatrixLinearExistsPred212.eventually (gt_mem_nhds e2)).and (tl'.eventually (gt_mem_nhds
      e2))).exists
  obtain ⟨x, hx, hb⟩ := CoreArithmeticNs2892.matrix_linear_eq_lem_192 (S := S) hn coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hz' h_step_hyp_14842 hw hL k a
  refine ⟨x, by linarith, ?_⟩
  show _ ≤ 𝔭.depth R * (S.norm_iff_lem 𝔭).convexMeasureDef_398 x ((S.norm_iff_lem 𝔭).ν (S.K Z w))
  nlinarith [hb, hk₂, ha₂]

private theorem convex_measure_exists_lem_38 {x : S.convexMeasureDef_686} {y : ℕ → S.A.M.F} (h : S.CoreArithmeticNs42 y x) (i : ℕ) : ∃ ρ,
    ConvexMeasureNs2026.ConvexMeasureNs836 (y i) ρ :=
  let ⟨ρ, hρ, _⟩ := h.1.range
  ⟨ρ i, hρ i⟩

private theorem convex_measure_le_lem_2208 {a b c a' b' c' : S.A.M.F} (ha : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 a ρ) (hb : ∃ ρ,
    ConvexMeasureNs2026.ConvexMeasureNs836 b ρ)
    (hc : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 c ρ) (ha' : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 a' ρ) (hb' : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 b' ρ)
    (hc' : ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 c' ρ) {l : ℝ} (hl : 0 ≤ l) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 a b c) / l - CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 a' b' c') / l ≤ dist a a' / l + dist b b' / l +
        dist c c' / l ∧
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 a b c) / l ≤ CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem a / l + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem b / l + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem c / l := by
  have h_le_hyp_4902 : ∀ {u v t : S.A.M.F}, (∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 u ρ) → (∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 v ρ) → (∃ ρ,
      ConvexMeasureNs2026.ConvexMeasureNs836 t ρ) →
      ∀ e : Fin 3, ∃ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 (![u, v, t] e) ρ := fun hu core_arithmetic_eq_lem_15176 ht e => by
    fin_cases e
    exacts [hu, core_arithmetic_eq_lem_15176, ht]
  have s0 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  obtain ⟨h₁, h₂⟩ := sum_le_of_inj_lem_18 S.A.mass inj_lt_lem_28 (h_le_hyp_4902 ha hb hc) (h_le_hyp_4902 ha' hb' hc') s0
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h₁ h₂
  rw [← sub_div, ← add_div, ← add_div, ← add_div, ← add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ hl, div_le_div_of_nonneg_right h₂ hl⟩
  have det_eq_lem_342 := dist_triangle (IsPrimeExistsPred2 S.A.mass (MatrixLinearNs1366 ℚ) ![a, b, c] (0, 1)) (IsPrimeExistsPred2 S.A.mass (MatrixLinearNs1366 ℚ) ![a', b',
      c'] (0, 1)) 0
  simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ConvexMeasureNs30.det_eq_lem_342]
  linarith

theorem tendsto_eq_lem_454 {x y z : S.X} {x' y' z'} (hx : S.CoreArithmeticNs42 x' x.1) (hy : S.CoreArithmeticNs42 y' y.1) (hz : S.CoreArithmeticNs42 z'
    z.1) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) /
        S.lam i) (R.U : Filter ℕ) (𝓝 (S.CoreArithmeticNs3092 x y z)) := by
  set f := fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
  have artin_galois_eq_lem_1644 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have primeDef_224 := fun (u : S.X) i => S.convex_measure_exists_lem_38 (S.prime_eq_lem_232 u) i
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x.1 + 1) + (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.1 + 1) +
      (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem z.1 + 1) := by
    filter_upwards [(CoreArithmeticNs42.tendsto_eq_lem_524 (S.prime_eq_lem_232 x)).1.eventually_le_const (lt_add_one _),
      (CoreArithmeticNs42.tendsto_eq_lem_524 (S.prime_eq_lem_232 y)).1.eventually_le_const (lt_add_one _),
      (CoreArithmeticNs42.tendsto_eq_lem_524 (S.prime_eq_lem_232 z)).1.eventually_le_const (lt_add_one _)] with i h₁ h₂ h₃
    rw [abs_of_nonneg (div_nonneg (convex_measure_eq_zero_lem_728 _) (artin_galois_eq_lem_1644 i))]
    have := (S.convex_measure_le_lem_2208 (primeDef_224 x i) (primeDef_224 y i) (primeDef_224 z i) (primeDef_224 x i) (primeDef_224 y i) (primeDef_224 z i) (artin_galois_eq_lem_1644 i)).2
    linarith
  have lim : Tendsto f (R.U : Filter ℕ) (𝓝 (S.CoreArithmeticNs3092 x y z)) := tendsto_eq_lem_214 R.U matrix_linear_mem_of_mvpoly_poly_lem_134
  have abelian_heights_eq_lem_3072 : Tendsto (fun i => dist (x' i) (S.rep x i) / S.lam i + dist (y' i) (S.rep y i) /
      S.lam i +
      dist (z' i) (S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using ((CoreArithmeticNs42.tendsto_eq_lem_554 hx (S.prime_eq_lem_232 x)).add (CoreArithmeticNs42.tendsto_eq_lem_554 hy (S.prime_eq_lem_232 y))).add
      (CoreArithmeticNs42.tendsto_eq_lem_554 hz (S.prime_eq_lem_232 z))
  have sum_ne_zero_of_abs_lem : Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (S.det_eq_lem_342 (x' i) (y' i) (z' i)) / S.lam i -
      f i) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) abelian_heights_eq_lem_3072
    have up := (S.convex_measure_le_lem_2208 (S.convex_measure_exists_lem_38 hx i) (S.convex_measure_exists_lem_38 hy i) (S.convex_measure_exists_lem_38 hz i) (primeDef_224 x i) (primeDef_224 y
        i) (primeDef_224 z i)
      (artin_galois_eq_lem_1644 i)).1
    have down := (S.convex_measure_le_lem_2208 (primeDef_224 x i) (primeDef_224 y i) (primeDef_224 z i) (S.convex_measure_exists_lem_38 hx i) (S.convex_measure_exists_lem_38 hy i)
        (S.convex_measure_exists_lem_38 hz i)
      (artin_galois_eq_lem_1644 i)).1
    rw [dist_comm (S.rep x i), dist_comm (S.rep y i), dist_comm (S.rep z i)] at down
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨up, by linarith⟩
  simpa using sum_ne_zero_of_abs_lem.add lim
theorem convex_measure_le_lem_3608 (x y z x' y' z' : S.X) : S.CoreArithmeticNs3092 x y z - S.CoreArithmeticNs3092 x' y' z' ≤ dist x x' + dist y y' +
    dist z z' := by
  have artin_galois_eq_lem_1644 : ∀ i, (0 : ℝ) ≤ S.lam i := fun i => Nat.cast_nonneg _
  have primeDef_224 := fun (u : S.X) i => S.convex_measure_exists_lem_38 (S.prime_eq_lem_232 u) i
  have abelian_heights_eq_lem_3072 := ((CoreArithmeticNs42.tendsto_eq_lem_554 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 x')).add (CoreArithmeticNs42.tendsto_eq_lem_554 (S.prime_eq_lem_232 y)
    (S.prime_eq_lem_232 y'))).add (CoreArithmeticNs42.tendsto_eq_lem_554 (S.prime_eq_lem_232 z) (S.prime_eq_lem_232 z'))
  exact le_of_tendsto_of_tendsto' ((S.tendsto_eq_lem_454 (S.prime_eq_lem_232 x) (S.prime_eq_lem_232 y) (S.prime_eq_lem_232 z)).sub
    (S.tendsto_eq_lem_454 (S.prime_eq_lem_232 x') (S.prime_eq_lem_232 y') (S.prime_eq_lem_232 z'))) abelian_heights_eq_lem_3072 fun i =>
    (S.convex_measure_le_lem_2208 (primeDef_224 x i) (primeDef_224 y i) (primeDef_224 z i) (primeDef_224 x' i) (primeDef_224 y' i) (primeDef_224 z' i) (artin_galois_eq_lem_1644 i)).1
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
