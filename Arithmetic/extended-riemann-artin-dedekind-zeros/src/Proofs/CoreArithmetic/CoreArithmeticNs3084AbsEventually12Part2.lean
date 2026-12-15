module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
public import Proofs.TensorLiouville.CoreArithmeticNs3084RankTensorLiouvilleLePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {j : ℕ}

theorem abs_eventually_lem_12 (I : Finset matrixDef_658) : ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), Nonempty (CMFieldProperties I j) :=
  Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun _ => CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem)

theorem core_arithmetic_exists_lem_554 [Nonempty (CMFieldProperties I j)] (x : ConvexMeasureNs406 matrixDef_658) : ∃ ω, (tensorLiouvilleDef_174 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (CMFieldProperties I j)›
  exact ⟨ω, fun h => by
    simpa [tensorLiouvilleDef_174, tensorLiouvilleDef_180] using congrFun h fun t => Option.rec ω (fun e => CMFieldProperties.convexMeasureDef_462 (x e) ω) t⟩

theorem tendsto_eq_lem_196 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a).sum_mem_of_ideal_lem_10) atTop (𝓝 0) := by
  simp_rw [TensorLiouvilleTellNs.tensor_liouville_eq_lem_278 _ ha]
  simpa using (tendsto_eq_lem_620 I x).const_mul a

theorem tendsto_exp_eq_lem_10 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a))).ex F s) polynomial_rings_prop_lem_16
      (𝓝 (Real.exp (a ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))) := by
  refine (core_arithmetic_eq_lem_15176.one a ha).congr fun j => ?_
  have h := CoreArithmeticNs3752.combinatorics_graph_eq_zero_lem_56 F (G := 1) hF (mvpoly_poly_eq_lem_28 1 (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)) hs
  rw [← abs_le_lem_1436, core_arithmetic_eq_zero_lem_710, core_arithmetic_eq_lem_11424, mul_one] at h; rw [h]
  exact le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx ha).1) one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx ha).2) one_pos)

theorem tendsto_eq_lem_506 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) :
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a))).IsMatrixDetNeZeroPred8 F) polynomial_rings_prop_lem_16
      (𝓝 (s * (a ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))) := by
  have h := tendsto_exp_eq_lem_10 hF hx core_arithmetic_eq_lem_15176 hs ha
  rw [← Real.log_exp (a ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2)]
  refine ((h.log (Real.exp_pos _).ne').const_mul s).congr' ?_
  filter_upwards [h.eventually (lt_mem_nhds (Real.exp_pos _))] with j hj
  simp only [CoreArithmeticNs3752.ex] at hj ⊢
  split_ifs at hj ⊢ <;> [exact absurd hj (lt_irrefl 0); (rw [Real.log_exp]; field_simp)]

theorem tendsto_eq_lem_300 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s)
    (ha : 0 ≤ a) (β : ℝ) :
    Tendsto (fun j => (tensorLiouvilleDef_164 s ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a)) (s * β)).ex F s) polynomial_rings_prop_lem_16
      (𝓝 (expIntegralDef (a * combinatoricsGraphDef_620 I x) β 0)) := by
  refine (core_arithmetic_eq_lem_15176.two a ha β).congr fun j => ?_
  have h := tensor_liouville_eq_of_matrix_lem_44 F hF hs 1 1 (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 (CMFieldProperties I j))
    (fun o : Bool => if o then ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a).up β else TensorLiouvilleTellNs.polynomialRingsDef_20 _) fun _ _ => 1
  simp only [apply_ite (TensorLiouvilleTellNs.tensorLiouvilleDef_6 · s), core_arithmetic_eq_lem_20840, core_arithmetic_eq_lem_11424, core_arithmetic_eq_zero_lem_710, mul_one] at h
  rw [tensorLiouvilleDef_164, h]
  have e := @abs_eq_lem_1264 I x j hx a ha
  refine le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => .core_arithmetic_eq_lem_114 _) ?_ _) one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => .core_arithmetic_eq_lem_114 _) ?_ _) one_pos) <;> intro o <;> cases o
  exacts [.core_arithmetic_eq_lem_114 _, e.1.up le_rfl, .core_arithmetic_eq_lem_114 _, e.2.up le_rfl]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
