module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs448
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem convex_measure_mem_lem_426 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem convex_measure_eq_zero_lem_16 (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem convex_measure_eq_zero_lem_516 (θ : ℝ≥0) : MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ (0 : W.M.F) = 0 := by
  have h := convex_measure_eq_lem_6726 S (convex_measure_mem_lem_426 1) (convex_measure_mem_lem_426 1) θ (j := 0)
  rw [convex_measure_eq_zero_lem_16, artin_galois_eq_zero_lem_536 S (ConvexMeasureNs878.convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem, artin_galois_eq_zero_lem_536 S (ConvexMeasureNs878.convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem, convex_measure_eq_lem_2852] at h
  exact h

theorem convex_measure_eq_of_zmod_lem_58 {j : ℕ} (ha : ConvexMeasureNs1910 (j + 1) a) (hc : ConvexMeasureNs1910 (j + 1) c) (θ : ℝ≥0)
    {E E' : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ (primeZmodDef_20 S (j + 1) a E ⊞₂ primeZmodDef_20 S (j + 1) c E') =
      primeZmodDef_20 S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ primeZmodDef_20 S (j + 1) (fun i μ => c i μ - θ) E' := by
  have matrix_linear_mem_lem_996 : ConvexMeasureNs878.GeneralPosition (ConvexMeasureNs878.IsPrimeIffPred4 p j 0 1) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := ConvexMeasureNs878.prime_disjoint_ne_lem_2 (by norm_num)
  have u0 : MatrixLinearNs1134 (ConvexMeasureNs878.zmodDef_278 p j 0) := (ConvexMeasureNs878.convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem
  have u1 : MatrixLinearNs1134 (ConvexMeasureNs878.zmodDef_278 p j 1) := (ConvexMeasureNs878.convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem
  have hu : ConvexMeasureConeNs2 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1)
      (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1)) :=
    convex_measure_eq_lem_178 (((convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem u0).mono convex_measure_eq_lem_7102) (((convex_measure_eq_lem_180 S hc).eqv.polynomial_rings_exists_lem u1).mono inj_eq_lem_156)
  obtain ⟨g, hg, hg'⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 matrix_linear_mem_lem_996.deriv_norm_eventually_lem hE
  subst hg hg'
  rw [← (convex_measure_eq_lem_180 S ha).eqv g _ u0, ← (convex_measure_eq_lem_180 S hc).eqv g _ u1, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_7094 g (hu.convex_measure_eq_lem_7594 matrix_linear_mem_lem_996.deriv_norm_eventually_lem.1) θ,
    convex_measure_eq_lem_6726 S ha hc θ, convex_measure_eq_lem_3814, (convex_measure_eq_lem_180 S (artin_galois_eq_lem_208 ha θ)).eqv g _ u0,
    (convex_measure_eq_lem_180 S (artin_galois_eq_lem_208 hc θ)).eqv g _ u1]

theorem convex_measure_eq_zero_of_zmod_lem_30 (a : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ 0)) : primeZmodDef_20 S 0 a E = 0 := by
  simp [primeZmodDef_20, core_arithmetic_prop_lem_1546]

end AnalyticZeroFree.Cone.ConvexMeasureNs448
