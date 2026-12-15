module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1106CoreArithmetic848
import Proofs.ConvexMeasure.CombinatoricsGraphNs1106IntegrableIntegralEq
import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs3666
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

theorem combinatorics_graph_lt_lem_304 (I : Finset matrixDef_658) : CombinatoricsGraphNs406 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := CombinatoricsGraphNs1106.combinatorics_graph_lt_lem_304 I
theorem CombinatoricsGraphNs406.IsCombinatoricsGraphLePred62 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (y : ℝ) : CombinatoricsGraphNs406 I (IsCombinatoricsGraphLePred62 x y) := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_598 h y
theorem CombinatoricsGraphNs406.add {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I' x') : CombinatoricsGraphNs406 (I ∪ I') (x.add x') :=
  CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_1902 h h'
theorem CombinatoricsGraphNs406.mono {I J : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (matrix_eq_zero_lem_168 : I ⊆ J) : CombinatoricsGraphNs406 J x := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_1630 h matrix_eq_zero_lem_168
theorem CombinatoricsGraphNs406.move {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : Renaming g I) :
    CombinatoricsGraphNs406 I (x.move g) := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_642 h hg
theorem convex_measure_eq_lem_310 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x ∧ ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add x = x := CombinatoricsGraphNs1106.combinatorics_graph_lt_lem_4 x
theorem combinatorics_graph_eq_lem_4610 (x x' : ConvexMeasureNs406 matrixDef_658) (y : ℝ) : IsCombinatoricsGraphLePred62 (x.add x') y = (IsCombinatoricsGraphLePred62 x y).add (IsCombinatoricsGraphLePred62 x' y) := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_4610 x x' y
theorem CombinatoricsGraphNs406.combinatorics_graph_le_lem_182 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x := CombinatoricsGraphNs1106.tendsto_eq_lem_276 h.2
theorem convex_measure_le_lem_1726 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : 0 ≤ ConvexMeasureNs406.integralDef_18 I x x :=
  CombinatoricsGraphNs1106.convex_measure_le_lem_1726 I x

namespace CombinatoricsGraphNs402
variable (h : CombinatoricsGraphNs402 r) (ρ : CoreArithmeticNs1212 r)
include h

private theorem matrix_linear_eq_lem_138 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun _ : Bool => IsCombinatoricsGraphLePred62 x) (fun _ => IsCombinatoricsGraphLePred62 x) fun _ _ => ConvexMeasureNs406.integralDef_18 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182

theorem combinatorics_graph_eq_lem_5990 : Nonempty (CombinatoricsGraphStruct40 ρ) := by
  classical
  obtain ⟨W⟩ := tensor_liouville_eq_lem_190 ρ.M _ _ le_sup_right
    ((CombinatoricsGraphNs1106.convex_measure_eq_lem_3336 (h.matrix_linear_eq_lem_138 (combinatorics_graph_lt_lem_304 ∅)) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have convex_measure_eq_lem_4362 : ∀ x : ConvexMeasureNs406 matrixDef_658, x.Chain2 → ConvexMeasureRingNs fun b => W.read Unit (combinatoricsGraphDef_232 ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    CombinatoricsGraphNs1106.measurable_exp_eq_lem (h.matrix_linear_eq_lem_138 ⟨hx, on⟩) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) W true
  exact ⟨⟨W, fun x => if hx : x.Chain2 then .convexMeasureDef_16 _ (convex_measure_eq_lem_4362 x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : CombinatoricsGraphStruct40 ρ)

theorem mass_2 : m.W.N.mass_2 = 1 :=
  CombinatoricsGraphNs1106.convex_measure_eq_lem_6894 (h.matrix_linear_eq_lem_138 (combinatorics_graph_lt_lem_304 ∅)) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) m.W true

theorem combinatorics_graph_eq_of_matrix_lem_96 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → ConvexMeasureNs406 matrixDef_658) (a : κ → ℝ)
    (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) (hx : ∀ i, (x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (x i)).step (a i)) := by
  have IsSumEqZeroPred6 : ∀ i, ((x i).move g).Chain2 := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((CombinatoricsGraphNs406.mono ⟨hx i, on⟩ subset_union_left).move (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 hg subset_union_right)).1
  have read : ∀ y : κ → ConvexMeasureNs406 matrixDef_658, (∀ i, (y i).Chain2) → ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_668 m.W le_sup_right v (fun i => CombinatoricsGraphNs1106.matrix_linear_eq_zero_lem_1060 ρ _ _ _ _)
        fun i => CombinatoricsGraphNs1106.convex_measure_le_lem_4042 ρ _ (CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) _ _
  rw [read _ IsSumEqZeroPred6, read x hx, CombinatoricsGraphNs1106.combinatorics_graph_eq_of_matrix_lem_36 h ρ _ hx a hg]

theorem mvpoly_poly_abs_eq_lem : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact CombinatoricsGraphNs1106.convex_measure_eq_lem_3312 (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _)
    (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658) (hx : x.Chain2) (hx' : x'.Chain2) (hI : x.ConvexMeasureNs1992 I)
    (hI' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (CombinatoricsGraphNs406.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = ConvexMeasureNs406.integralDef_18 I x x := ⟨_, Real.sq_sqrt (convex_measure_le_lem_1726 I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = ConvexMeasureNs406.integralDef_18 I' x' x' := ⟨_, Real.sq_sqrt (convex_measure_le_lem_1726 I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @CombinatoricsGraphNs1106.convex_measure_eq_lem_1754 _ _ _ _ _ _ _ _ _ _ frame (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) (fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _) m.W
  have matrixDef_400 : tensorLiouvilleDef_126 (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have h_step_hyp_5656 : tensorLiouvilleDef_126 (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have h_step_hyp_52372 : tensorLiouvilleDef_126 (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : tensorLiouvilleDef_126 (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have h_step_hyp_10292 : tensorLiouvilleDef_126 (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have submoduleDef_176 : tensorLiouvilleDef_126 (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : norm_integral_eq_of_measurable_lem (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, matrixDef_400, h_step_hyp_5656, h_step_hyp_52372, mul_zero, add_zero]
  refine convex_measure_eq_lem_7478 ?_ ?_
  · rw [← sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _), norm, ← convex_measure_eq_zero_lem_266, submoduleDef_176]
  · rw [norm, convex_measure_eq_lem_500, xz, convex_measure_eq_lem_500, h_step_hyp_10292]

end CombinatoricsGraphNs402
end PlacedTensorLiouville.LiouvilleMeasureExtraction
