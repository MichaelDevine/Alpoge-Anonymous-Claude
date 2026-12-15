module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1106CombinatoricsGraph1578Part2
public import Proofs.TensorLiouville.LiouvilleMeasureExtractiLenTensorLiouvilleEqPart2
import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
open CoreArithmeticNs170.Sub

def coreArithmeticDef_848 {C C' : Type} (f : C → C') : Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem combinatorics_graph_eq_of_matrix_lem_36 {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)} (h : CombinatoricsGraphNs402 r) (ρ : CoreArithmeticNs1212 r)
    {ι σ : Type} [Fintype ι] [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → ConvexMeasureNs406 matrixDef_658}
    (hx : ∀ i, (x i).Chain2) (b : ι → ℝ) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : ConvexMeasureNs1526 g) :
    ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => combinatoricsGraphDef_232 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩))
        (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)) =
      ρ.M.rel ((det_ne_zero_of_lin_indep_lem v fun i => combinatoricsGraphDef_232 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩))
        (pow σ (ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)) := by
  let P := {y : ConvexMeasureNs406 matrixDef_658 // y.Chain2}
  let f₁ : P → ConvexMeasureNs406 matrixDef_658 := Subtype.val
  let f₂ : P → ConvexMeasureNs406 matrixDef_658 := fun y => y.1.move g
  let ρ₂ := ρ.pull (coreArithmeticDef_848 f₂) (coreArithmeticDef_848 f₂)
  let z : Tag P := ⟨⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, (combinatorics_graph_lt_lem_304 ∅).1⟩, 0⟩
  let γ : ι → ℝ → P := fun i y => ⟨IsCombinatoricsGraphLePred62 (x i) y, combinatorics_graph_eq_lem_568 (hx i) y⟩
  have hc := CoreArithmeticNs1212.CoreArithmeticNs262.tensor_liouville_eq_of_matrix_lem_4 (c := 1) (by
      intro _ _ _ _ b a m; rw [one_mul]
      exact h.move (Tag.map f₁ ∘ b) (Tag.map f₁ ∘ a) m g (fun k => (b k).c.2) (fun i => (a i).c.2)
        hg)
    (ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_150 v fun i =>
      CoreArithmeticNs1212.tensor_liouville_eq_lem_736 (ρ.pull (coreArithmeticDef_848 f₁) (coreArithmeticDef_848 f₁)) ρ₂ z (γ i) 0 (b i)) (ConvexMeasureRealNs2.core_arithmetic_eq_lem_3360 z)
  have e₁ (i : ι) : ρ₂.core_arithmetic_prop_lem_2 z (γ i) 0 (b i) = combinatoricsGraphDef_232 ρ ((x i).move g) 0 (b i) :=
    congrArg₂ (fun t γ => ρ.core_arithmetic_prop_lem_2 ⟨t, 0⟩ γ 0 (b i)) (combinatorics_graph_eq_lem_5764 g) (funext (combinatorics_graph_eq_lem_1424 _ _ · |>.symm))
  have e₂ : ρ₂.K z = ρ.K ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ := congrArg (fun t => ρ.K ⟨t, 0⟩) (combinatorics_graph_eq_lem_5764 g)
  simp only [ENNReal.coe_one, one_mul, e₁, e₂] at hc
  exact hc

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs1106
