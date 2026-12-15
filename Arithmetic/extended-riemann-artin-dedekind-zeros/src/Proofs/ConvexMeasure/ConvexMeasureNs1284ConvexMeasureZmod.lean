module
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem convex_measure_prop_of_zmod_lem_76 {y : M.F} (hy : ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ y) (σ : ℝ → OnePoint (ZMod p)) :
    ConvexMeasureNs1696 (IsAbsZmodZmodExistsPred B σ) y := by
  intro q hq
  have h_eq_hyp_3362 := (convex_measure_prop_of_zmod_lem B σ).matrix_linear_eq_lem_3368 q hq
  rcases hq with ⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩
  · have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨hV, hV'⟩ := matrix_linear_eq_zero_lem_1516 B ha matrix_linear_le_lem_662
    refine core_arithmetic_le_lem_4096 h_eq_hyp_3362 ?_ ?_
    · change 0 ≤ tensorLiouvilleDef_126 y (V B a)
      rw [hV]
      exact core_arithmetic_le_lem_5054 (hy a ha _).1 (hy a ha _).1
    · change 0 ≤ tensorLiouvilleDef_126 y (V' B a)
      rw [hV']
      exact core_arithmetic_le_lem_5054 (hy a ha _).2 (hy a ha _).2
  · exact core_arithmetic_le_lem_4096 h_eq_hyp_3362 (hy b hb t).1 (hy b hb (zmodZmodDef_6 t)).2

theorem convex_measure_mem_of_zmod_lem {b : ℝ → ℝ≥0} (hb : ConvexMeasureNs1140 p b) (v : OnePoint (ZMod p)) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 B b v ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) :=
  (convex_measure_prop_of_zmod_lem B _).convex_measure_mem_lem_12 (n' := hyp B b (zmodZmodDef_6 v)) (Or.inr ⟨b, v, hb, fun _ _ => rfl, rfl⟩)

theorem convex_measure_mem_of_zmod_lem_6 {a : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a) (σ : ℝ → OnePoint (ZMod p)) :
    V B a ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B σ) :=
  (convex_measure_prop_of_zmod_lem B σ).convex_measure_mem_lem_12 (n' := V' B a) (Or.inl ⟨a, ha, rfl⟩)

theorem IsMvpolyPolyEqPred34 {a b d c : ℝ → ℝ≥0} (ha : ConvexMeasureNs1140 p a) (hb : ConvexMeasureNs1140 p b) (hd : ConvexMeasureNs1140 p d)
    (hc : ConvexMeasureNs1140 p c) (ω β : ℝ≥0) {y : M.F} (hy : ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ y) (v : OnePoint (ZMod p)) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 B (ω • a + d) v ⊞₂ V B (β • b + c)) ⊞₂ y =
      (ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B a v ⊞₂ β • V B b) ⊞₂ ((matrix_linear_prop_of_mvpoly_poly_lem_16 B d v ⊞₂ V B c) ⊞₂ y) := by
  have hC := (convex_measure_prop_of_zmod_lem B (fun _ => v)).core_arithmetic_prop_lem_440
  have h1 : matrix_linear_prop_of_mvpoly_poly_lem_16 B (ω • a + d) v = ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B a v ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B d v := by
    show B.F (ω • a + d) (absZmodDef_34 v) = ω • B.F a (absZmodDef_34 v) ⊞₂ B.F d (absZmodDef_34 v)
    rw [B.convex_measure_eq_lem_6122 (ha.smul ω) hd (matrix_linear_ne_zero_of_zmod_lem_20 v), B.convex_measure_eq_lem_2454 ha ω (matrix_linear_ne_zero_of_zmod_lem_20 v)]
  have h2 : V B (β • b + c) = β • V B b ⊞₂ V B c := by
    rw [convex_measure_eq_lem_3098 B (hb.smul β) hc, convex_measure_ne_lem_114 B hb β]
  have x1 : ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B a v ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := hC.smul ω _ (convex_measure_mem_of_zmod_lem B ha v)
  have core_arithmetic_le_lem_5742 : matrix_linear_prop_of_mvpoly_poly_lem_16 B d v ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := convex_measure_mem_of_zmod_lem B hd v
  have matrix_linear_mem_lem_1776 : β • V B b ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := hC.smul β _ (convex_measure_mem_of_zmod_lem_6 B hb _)
  have matrix_linear_ne_zero_lem_38 : V B c ∈ CoreArithmeticNs2600 (IsAbsZmodZmodExistsPred B fun _ => v) := convex_measure_mem_of_zmod_lem_6 B hc _
  rw [h1, h2]
  have h4 : ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B a v ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B d v ⊞₂ (β • V B b ⊞₂ V B c) =
      ω • matrix_linear_prop_of_mvpoly_poly_lem_16 B a v ⊞₂ β • V B b ⊞₂ (matrix_linear_prop_of_mvpoly_poly_lem_16 B d v ⊞₂ V B c) := by
    rw [hC.convex_measure_eq_lem_18 x1 core_arithmetic_le_lem_5742 (hC.box _ matrix_linear_mem_lem_1776 _ matrix_linear_ne_zero_lem_38), ← hC.convex_measure_eq_lem_18 core_arithmetic_le_lem_5742 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, convex_measure_eq_lem_5090 (matrix_linear_prop_of_mvpoly_poly_lem_16 B d v) (β • V B b),
      hC.convex_measure_eq_lem_18 matrix_linear_mem_lem_1776 core_arithmetic_le_lem_5742 matrix_linear_ne_zero_lem_38, ← hC.convex_measure_eq_lem_18 x1 matrix_linear_mem_lem_1776 (hC.box _ core_arithmetic_le_lem_5742 _ matrix_linear_ne_zero_lem_38)]
  rw [h4]
  exact CoreArithmeticNs2600.convex_measure_eq_lem_18 (hC.box _ x1 _ matrix_linear_mem_lem_1776) (CoreArithmeticNs2600.abs_le_lem_984 (hC.box _ core_arithmetic_le_lem_5742 _ matrix_linear_ne_zero_lem_38)) (convex_measure_prop_of_zmod_lem_76 B hy _)

theorem convex_measure_prop_of_zmod_lem_92 {γ d c : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hd : ConvexMeasureNs1140 p d) (hc : ConvexMeasureNs1140 p c)
    (h_ne_hyp_162 : ∀ μ, γ μ * d μ = 0) (h_lt_hyp_1422 : ∀ μ, γ μ * c μ = 0) {y : M.F} (hy : ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ y)
    (v : OnePoint (ZMod p)) : MatrixLinearProductsNs B γ ((matrix_linear_prop_of_mvpoly_poly_lem_16 B d v ⊞₂ V B c) ⊞₂ y) := by
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have core_arithmetic_exists_lem_828 : ∀ μ, d μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_ne_hyp_162 μ
  have hc0 : ∀ μ, c μ * γ μ = 0 := fun μ => by rw [mul_comm]; exact h_lt_hyp_1422 μ
  refine MatrixLinearProductsNs.box (MatrixLinearProductsNs.box (matrix_linear_eq_lem_6376 hd hγ core_arithmetic_exists_lem_828 v) ?_) (hy γ hγ)
  rw [(matrix_linear_eq_zero_lem_1516 B hc matrix_linear_le_lem_662).1]
  exact MatrixLinearProductsNs.box (matrix_linear_eq_lem_6376 hc hγ hc0 _) (matrix_linear_eq_lem_6376 hc hγ hc0 _)

theorem convex_measure_eq_zero_of_zmod_lem_42 (N : Finset (OnePoint (ZMod p))) : zmodZmodDef_106 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sum_le_lem_710 N _).trans (by simp)) (by positivity)

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
