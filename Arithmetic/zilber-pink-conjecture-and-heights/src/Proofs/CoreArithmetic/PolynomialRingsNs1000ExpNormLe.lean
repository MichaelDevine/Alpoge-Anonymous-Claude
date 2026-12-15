import Proofs.CoreArithmetic.PolynomialRingsNs1000NormLe46

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.H
variable {D : PolynomialRingsNs280}

theorem exp_norm_le_lem_2 (sys : IsCoreArithmeticLtPred76) (norm_sum_exists_of_compact_lem : IsExpNormExistsPred26) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ normSumProdDef D θ 𝒯 y := by
  obtain ⟨𝒞, fin, polynomial_rings_iff_lem_290, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, arithmeticAction γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ normSumProdDef D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := norm_sum_exists_of_compact_lem D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← combinatorics_graph_eq_lem_78 hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := polynomial_rings_iff_lem_290 y hy; hC c hc y hy γ hγ m⟩

theorem core_arithmetic_eq_lem_18106 : IsComplexAnalyticEqPred52 := fun _ tensor_liouville_eq_lem_38 sys norm_sum_exists_of_compact_lem D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, matrixLinearDef_1292, polynomial_rings_iff_lem_290⟩ := tensor_liouville_eq_lem_38 D
  obtain ⟨C, C0, low⟩ := exp_norm_le_lem_2 sys norm_sum_exists_of_compact_lem hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, MatrixLinearNs2350 D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * normSumProdDef D θ 𝒯 y ≤ normSumProdDef D θ 𝒯 (matrix_linear_eq_lem_120 D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := norm_sum_exists_of_compact_lem D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := norm_le_lem_46 (matrixLinearDef_1292 c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (linear_recurrence_eq_lem_486 i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_500 (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖matrix_linear_eq_lem_120 D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := polynomial_rings_iff_lem_290 y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * submoduleDef_162 γ, det_eq_lem_318 a (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ), ?_⟩
  rw [core_arithmetic_mem_lem_614, ← combinatorics_graph_eq_lem_78 hb hy hγ]
  exact b _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ) hy) hs

end PureShimura.Z.PolynomialRingsNs1000
