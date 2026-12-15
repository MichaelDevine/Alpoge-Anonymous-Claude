module

public import Proofs.CoreArithmetic.CoreArithmeticStepNs4StepCoreArithmeticEq

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticStepNs4

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

section Carry
variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
  {M m : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem combinatorics_graph_eq_lem_476 (a : ℕ) (c : Pl → ℤ) (b : Box M) (d : Box m) (π : Pl) :
    coreArithmeticDef_1734 e a (mvpolyPolyDef_248 e 1 c b) d π = coreArithmeticDef_1734 e a b d π := by
  simp only [coreArithmeticDef_1734, zmod_eq_lem_154]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem combinatorics_graph_eq_lem_644 (a : ℕ) (b : Box M) (d : Box m) (π : Pl) :
    coreArithmeticDef_1734 e a (e.convexMeasureDef_64 b) (e.convexMeasureDef_64 d) π = coreArithmeticDef_1734 e a b d π := by
  simp [coreArithmeticDef_1734, CombinatoricsGraphPairNs.convexMeasureDef_64, core_arithmetic_eq_lem_14260 e π]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem abs_le_lem_60 {a : ℕ} (ha : 1 ≤ a) (b : Box M) (d : Box m) (π : Pl) :
    |(coreArithmeticDef_1734 e a b d π : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℤ) < a := by exact_mod_cast ha
  set x : ℤ := (((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ)
  set y : ℤ := (((d (e.up π)).val % a : ℕ) : ℤ)
  have hx0 : 0 ≤ x := Int.emod_nonneg _ ha0.ne'
  have hx1 : x < a := Int.emod_lt_of_pos _ ha0
  have hy0 : 0 ≤ y := Int.natCast_nonneg _
  have hy1 : y < a := by
    have := Nat.mod_lt ((d (e.up π)).val) (by omega : 0 < a)
    simp only [y]
    exact_mod_cast this
  have h0 : 0 ≤ (x + y) / (a : ℤ) := Int.ediv_nonneg (by omega) ha0.le
  have h1 : (x + y) / (a : ℤ) ≤ 1 := by
    rw [Int.ediv_le_iff_le_mul ha0]
    omega
  have : coreArithmeticDef_1734 e a b d π = (x + y) / (a : ℤ) := rfl
  rw [this, abs_le]
  constructor
  · have : (0 : ℝ) ≤ (((x + y) / (a : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
    linarith
  · exact_mod_cast h1

def combinatoricsGraphDef_388 (a : ℕ) (s : Finset Pl) (b : Box M) (d : Box m) : Box M :=
  mvpolyPolyDef_248 e 1 (fun π => if π ∈ s then -coreArithmeticDef_1734 e a b d π else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem combinatorics_graph_eq_zero_lem_234 (a : ℕ) (b : Box M) (d : Box m) : combinatoricsGraphDef_388 e a ∅ b d = b := by
  have : (fun π : Pl => if π ∈ (∅ : Finset Pl) then -coreArithmeticDef_1734 e a b d π else 0) = 0 := by
    funext π
    simp
  rw [combinatoricsGraphDef_388, this, bij_lt_lem]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem combinatorics_graph_eq_lem_4858 (a : ℕ) {s : Finset Pl} {π : Pl} (hπ : π ∉ s) (b : Box M) (d : Box m) :
    combinatoricsGraphDef_388 e a (insert π s) b d =
      coreArithmeticDef_450 e π (fun c => -coreArithmeticDef_1734 e a c.1 c.2 π) (combinatoricsGraphDef_388 e a s b d) d := by
  unfold coreArithmeticDef_450 combinatoricsGraphDef_388
  rw [core_arithmetic_eq_lem_11986]
  congr 1
  funext π'
  simp only [Pi.add_apply, core_arithmetic_eq_lem_12464, combinatorics_graph_eq_lem_644, Finset.mem_insert]
  by_cases h : π' = π
  · subst h
    simp [hπ]
  · simp [h]

omit [Fintype σ] [DecidableEq σ] in
theorem combinatorics_graph_eq_lem_5370 (a : ℕ) (b : Box M) (d : Box m) :
    combinatoricsGraphDef_388 e a Finset.univ b d = mvpolyPolyDef_248 e 1 (fun π => -coreArithmeticDef_1734 e a b d π) b := by
  simp [combinatoricsGraphDef_388]

end Carry

section Loop
variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem combinatorics_graph_eq_lem_2882 {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.ConvexMeasureNs1206 sc (M α) (st' α)) (y₀ : ConvexMeasureNs1988 w (Box m))
    {a : ℕ} (ha : 1 ≤ a) {A : towerBound → Box M} {X : towerBound → Box m} (h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) {δ₁ : ℝ}
    (hM : ∀ π, 4 ≤ M (e.lo π))
    (hδ : ∀ π, 50 * sc.e + 20 * coreArithmeticDef_620 (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤ δ₁)
    (hH : H (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (A o)) (fun o => e.convexMeasureDef_64 (X o))) ≤ sc.G) (s : Finset Pl) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => combinatoricsGraphDef_388 e a s (A o) (X o)) X) ∧
      dist ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A ⊞₂ (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X)
        ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => combinatoricsGraphDef_388 e a s (A o) (X o)) ⊞₂
          (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X) ≤ s.card * δ₁ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [combinatorics_graph_eq_zero_lem_234, dist_self, Finset.card_empty, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact h_log_hyp_334
  | insert π s hπ ih =>
    obtain ⟨hu, hd⟩ := ih
    have heq : (fun o => combinatoricsGraphDef_388 e a (insert π s) (A o) (X o)) =
        fun o => coreArithmeticDef_450 e π (fun c => -coreArithmeticDef_1734 e a c.1 c.2 π) (combinatoricsGraphDef_388 e a s (A o) (X o)) (X o) :=
      funext fun o => combinatorics_graph_eq_lem_4858 e a hπ (A o) (X o)
    rw [heq]
    refine ⟨core_arithmetic_eq_lem_14146 e hu π _, ?_⟩
    have mvpoly_poly_ideal_exists_lem_42 : (fun o => e.convexMeasureDef_64 (combinatoricsGraphDef_388 e a s (A o) (X o))) = fun o => e.convexMeasureDef_64 (A o) :=
      funext fun o => core_arithmetic_eq_lem_12464 e _ _
    have h_lt_hyp_1960 : H (mvpoly_poly_eq_lem_28 (fun o => e.convexMeasureDef_64 (combinatoricsGraphDef_388 e a s (A o) (X o))) (fun o => e.convexMeasureDef_64 (X o))) ≤ sc.G := by
      rw [mvpoly_poly_ideal_exists_lem_42]
      exact hH
    have step := core_arithmetic_eq_of_abs_lem_60 e J' y₀ hu π (fun c => -coreArithmeticDef_1734 e a c.1 c.2 π)
      (fun c => by push_cast; rw [abs_neg]; exact abs_le_lem_60 e ha c.1 c.2 π) (hM π) h_lt_hyp_1960
    rw [Finset.card_insert_of_notMem hπ]
    push_cast
    linarith [dist_triangle ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y A ⊞₂ (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X)
      ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => combinatoricsGraphDef_388 e a s (A o) (X o)) ⊞₂
          (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X)
      ((convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
          (fun o => coreArithmeticDef_450 e π (fun c => -coreArithmeticDef_1734 e a c.1 c.2 π) (combinatoricsGraphDef_388 e a s (A o) (X o)) (X o)) ⊞₂
          (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 y₀).Y X), hδ π]

end Loop
end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
