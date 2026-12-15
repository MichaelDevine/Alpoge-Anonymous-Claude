module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
public import Proofs.TensorLiouville.CoreArithmeticNs3084RankTensorLiouvilleLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

variable {F : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {j : ℕ}

theorem abs_eventually_lem_12 (I : Finset matrixDef_658) : ∀ᶠ j in (polynomial_rings_prop_lem_16 : Filter ℕ), Nonempty (CMFieldProperties I j) :=
  ((eventually_ge_atTop #I).mono fun _ => CMFieldProperties.schemes_curves_nonempty_of_mvpoly_poly_lem).filter_mono Nat.hyperfilter_le_atTop

theorem core_arithmetic_exists_lem_554 [Nonempty (CMFieldProperties I j)] (x : ConvexMeasureNs406 matrixDef_658) : ∃ ω, (tensorLiouvilleDef_174 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (CMFieldProperties I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (tensorLiouvilleDef_174 I j x).T ω (Option.rec ω fun e => ω.convexMeasureDef_462 (x e)) = 0 := congrFun h _
  simp [tensorLiouvilleDef_174, tensorLiouvilleDef_180] at h1

theorem tendsto_eq_lem_196 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a).sum_mem_of_ideal_lem_10) atTop (𝓝 0) := by
  simpa only [TensorLiouvilleTellNs.tensor_liouville_eq_lem_278 _ ha, mul_zero] using (tendsto_eq_lem_620 I x).const_mul a

theorem tendsto_exp_eq_lem_10 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a))).ex F s) polynomial_rings_prop_lem_16
      (𝓝 (Real.exp (a ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))) := by
  refine (core_arithmetic_eq_lem_15176.one a ha).congr fun j => ?_
  have h := CoreArithmeticNs3752.combinatorics_graph_eq_zero_lem_56 F (G := 1) hF (mvpoly_poly_eq_lem_28 1 (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a)) hs
  rw [← abs_le_lem_1436, core_arithmetic_eq_zero_lem_710, core_arithmetic_eq_lem_11424, mul_one] at h
  rw [h]
  exact le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx ha).1) one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (matrix_eq_lem_876 (TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (abs_eq_lem_1264 hx ha).2) one_pos)

theorem tendsto_eq_lem_506 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 _) ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a))).IsMatrixDetNeZeroPred8 F) polynomial_rings_prop_lem_16
      (𝓝 (s * (a ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))) := by
  have h := ((tendsto_exp_eq_lem_10 hF hx core_arithmetic_eq_lem_15176 hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((abs_eventually_lem_12 I).mono fun j hj => ?_)
  beta_reduce
  rw [complex_analytic_eq_lem_660 F (core_arithmetic_ne_zero_lem_112 s (by exact core_arithmetic_exists_lem_554 x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem tendsto_eq_lem_300 (hF : F.WittSubspaceNs908) (hx : x.CombinatoricsGraphNs34) (core_arithmetic_eq_lem_15176 : TendstoTendstoExpStruct F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (tensorLiouvilleDef_164 s ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 (s * a)) (s * β)).ex F s) polynomial_rings_prop_lem_16
      (𝓝 (expIntegralDef (a * combinatoricsGraphDef_620 I x) β 0)) := by
  refine (core_arithmetic_eq_lem_15176.two a ha β).congr fun j => ?_
  have h := tensor_liouville_eq_of_matrix_lem_44 F hF hs 1 1 (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 _)
    (fun o : Bool => if o then ((tensorLiouvilleDef_174 I j x).tensorLiouvilleDef_6 a).up β else TensorLiouvilleTellNs.polynomialRingsDef_20 _) fun _ _ => 1
  simp only [apply_ite (TensorLiouvilleTellNs.tensorLiouvilleDef_6 · s), core_arithmetic_eq_zero_lem_710, core_arithmetic_eq_lem_20840, core_arithmetic_eq_lem_11424, mul_one] at h
  rw [tensorLiouvilleDef_164, h]
  refine le_antisymm (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (fun o => ?_) _) one_pos)
    (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun _ => TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _) (fun o => ?_) _) one_pos)
  · cases o
    · exact TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _
    · exact (abs_eq_lem_1264 hx ha).1.up le_rfl
  · cases o
    · exact TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _
    · exact (abs_eq_lem_1264 hx ha).2.up le_rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
