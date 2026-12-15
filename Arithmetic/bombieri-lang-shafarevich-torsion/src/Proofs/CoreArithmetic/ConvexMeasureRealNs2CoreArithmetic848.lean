module

public import Proofs.ConvexMeasure.ConvexMeasureRealNs2CutConvexMeasureEq

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} {I : Finset matrixDef_658} {A : MatrixStruct58 r I}
  {ι σ : Type} [Fintype ι] [Fintype σ]

def coreArithmeticDef_848 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem core_arithmetic_eq_of_matrix_lem_622 (ρ : CoreArithmeticNs1212 r) (ρ' : CoreArithmeticNs1212 A.r) (v : Matrix σ ι ℚ) {x : ι → ConvexMeasureNs406 matrixDef_658} (hx : ∀ i, CombinatoricsGraphNs406 I (x i))
    (b : ι → ℝ) : ρ'.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => core_arithmetic_prop_lem_2390 ρ' (x i) 0 (b i)) ⊔ pow σ (CoreArithmeticNs98 ρ')) (pow σ (CoreArithmeticNs98 ρ')) =
      ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => combinatoricsGraphDef_232 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩))
        (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)) := by
  let val : Tag {y // CombinatoricsGraphNs406 I y} →o Tag (ConvexMeasureNs406 matrixDef_658) := coreArithmeticDef_848 Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (coreArithmeticDef_848 fun y : {y // CombinatoricsGraphNs406 I y} => A.pc y) (coreArithmeticDef_848 fun y : {y // CombinatoricsGraphNs406 I y} => A.pr y)
  let k₀ : Tag {y // CombinatoricsGraphNs406 I y} := ⟨⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, combinatorics_graph_lt_lem_304 I⟩, 0⟩
  have steps := core_arithmetic_eq_of_matrix_lem_150 v fun i => ρ₀.tensor_liouville_eq_lem_736 ρ₁ k₀ (fun y => ⟨IsCombinatoricsGraphLePred62 (x i) y, (hx i).IsCombinatoricsGraphLePred62 y⟩) 0 (b i)
  have := CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (core_arithmetic_eq_lem_3360 k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this

theorem core_arithmetic_eq_of_matrix_lem_268 {ρ : CoreArithmeticNs1212 r} (m : CombinatoricsGraphStruct40 ρ) (ρ' : CoreArithmeticNs1212 A.r) (v : Matrix σ ι ℤ) {x : ι → ConvexMeasureNs406 matrixDef_658}
    (hx : ∀ i, CombinatoricsGraphNs406 I (x i)) (β₀ : ι → ℝ) (β : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (x i)).step (β - β₀ i)) = IsConvexMeasureLePred122 ρ' (v.map (↑)) x β₀ β := by
  have up : ∀ i, combinatoricsGraphDef_232 ρ (x i) 0 (β - β₀ i) ≤ ρ.U ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⊔ ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ := fun i => by
    simpa only [convex_measure_eq_lem_6984] using convex_measure_le_lem_2410 ρ ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ (IsCombinatoricsGraphLePred62 (x i)) 0 (β - β₀ i)
  rw [IsConvexMeasureLePred122, card_le_lem_910, core_arithmetic_eq_of_matrix_lem_622 ρ ρ' _ hx, ← core_arithmetic_eq_of_matrix_lem_668 m.W le_sup_right v (fun i => matrix_linear_eq_zero_lem_1060 ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureRealNs2
