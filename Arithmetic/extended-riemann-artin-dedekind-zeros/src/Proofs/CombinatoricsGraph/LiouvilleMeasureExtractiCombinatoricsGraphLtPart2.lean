module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphLePart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1106CoreArithmetic848Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs1106IntegrableIntegralEqPart2
import Proofs.CoreArithmetic.ConvexMeasureRealNs2RelAbsLe1920Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open CoreArithmeticNs3666
variable {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

theorem combinatorics_graph_lt_lem_304 (I : Finset matrixDef_658) : CombinatoricsGraphNs406 I ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := CombinatoricsGraphNs1106.combinatorics_graph_lt_lem_304 I

theorem CombinatoricsGraphNs406.IsCombinatoricsGraphLePred62 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (y : ℝ) : CombinatoricsGraphNs406 I (IsCombinatoricsGraphLePred62 x y) :=
  CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_598 h y

theorem CombinatoricsGraphNs406.add {I I' : Finset matrixDef_658} {x x' : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (h' : CombinatoricsGraphNs406 I' x') :
    CombinatoricsGraphNs406 (I ∪ I') (x.add x') := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_1902 h h'

theorem CombinatoricsGraphNs406.mono {I J : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) (matrix_eq_zero_lem_168 : I ⊆ J) : CombinatoricsGraphNs406 J x :=
  CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_1630 h matrix_eq_zero_lem_168

theorem CombinatoricsGraphNs406.move {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}
    (hg : Renaming g I) : CombinatoricsGraphNs406 I (x.move g) := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_642 h hg

theorem convex_measure_eq_lem_310 (x : ConvexMeasureNs406 matrixDef_658) : x.add ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = x ∧ ConvexMeasureNs406.mvpoly_poly_eq_lem_20.add x = x :=
  CombinatoricsGraphNs1106.combinatorics_graph_lt_lem_4 x

theorem combinatorics_graph_eq_lem_4610 (x x' : ConvexMeasureNs406 matrixDef_658) (y : ℝ) : IsCombinatoricsGraphLePred62 (x.add x') y = (IsCombinatoricsGraphLePred62 x y).add (IsCombinatoricsGraphLePred62 x' y) :=
  CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_4610 x x' y

theorem CombinatoricsGraphNs406.combinatorics_graph_le_lem_182 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (h : CombinatoricsGraphNs406 I x) : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x :=
  CombinatoricsGraphNs1106.tendsto_eq_lem_276 h.2

theorem convex_measure_le_lem_1726 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : 0 ≤ ConvexMeasureNs406.integralDef_18 I x x :=
  CombinatoricsGraphNs1106.convex_measure_le_lem_1726 I x

private theorem core_arithmetic_eq_zero_lem_70 {J : Type} {x : J → ConvexMeasureNs406 matrixDef_658} : ∀ j, IsCombinatoricsGraphLePred62 (x j) 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 :=
  fun _ => CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 _

namespace CombinatoricsGraphNs402
variable (h : CombinatoricsGraphNs402 r) (ρ : CoreArithmeticNs1212 r)
include h

private theorem matrix_linear_eq_lem_138 {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun _ : Bool => IsCombinatoricsGraphLePred62 x) (fun _ => IsCombinatoricsGraphLePred62 x) fun _ _ => ConvexMeasureNs406.integralDef_18 I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182

theorem combinatorics_graph_eq_lem_5990 : Nonempty (CombinatoricsGraphStruct40 ρ) := by
  have h0 := matrix_linear_eq_lem_138 h (combinatorics_graph_lt_lem_304 ∅)
  obtain ⟨W⟩ := tensor_liouville_eq_lem_190 ρ.M _ _ le_sup_right
    (by rw [CombinatoricsGraphNs1106.convex_measure_eq_lem_3336 h0 core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70 ρ true]; simp)
  classical
  let F : ConvexMeasureNs406 matrixDef_658 → W.N.F := fun x => if hx : x.Chain2 then
    FilteredRingGrading.convexMeasureDef_16 _ (CombinatoricsGraphNs1106.measurable_exp_eq_lem (matrix_linear_eq_lem_138 h ⟨hx, hx.1.choose_spec⟩) core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70 W true) else 0
  exact ⟨⟨W, F, fun x hx b => by simp [F, hx]⟩⟩

variable {ρ} (m : CombinatoricsGraphStruct40 ρ)

theorem mass_2 : m.W.N.mass_2 = 1 := CombinatoricsGraphNs1106.convex_measure_eq_lem_6894 (matrix_linear_eq_lem_138 h (combinatorics_graph_lt_lem_304 ∅)) core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70 m.W true

theorem combinatorics_graph_eq_of_matrix_lem_96 {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → ConvexMeasureNs406 matrixDef_658)
    (a : κ → ℝ) (g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)) (hx : ∀ i, (x i).Chain2) (hg : ConvexMeasureNs1526 g) :
    ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F ((x i).move g)).step (a i)) =
      ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (m.F (x i)).step (a i)) := by
  have hc : ∀ i, ((x i).move g).Chain2 := fun i => by
    obtain ⟨I, hI⟩ := (hx i).1
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hg
    exact ((CombinatoricsGraphNs406.mono ⟨hx i, hI⟩ subset_union_left).move
      (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 matrix_eq_zero_lem_168 subset_union_right)).1
  have read := fun y : κ → ConvexMeasureNs406 matrixDef_658 => ConvexMeasureRealNs2.core_arithmetic_eq_of_matrix_lem_668 m.W le_sup_right v
    (fun i => CombinatoricsGraphNs1106.matrix_linear_eq_zero_lem_1060 ρ _ (IsCombinatoricsGraphLePred62 (y i)) 0 (a i))
    (fun i => CombinatoricsGraphNs1106.convex_measure_le_lem_4042 ρ _ (CombinatoricsGraphNs1106.convex_measure_eq_lem_6984 (y i)) 0 (a i))
  simp only [m.step _ (hc _), m.step _ (hx _)]
  rw [read, read, CombinatoricsGraphNs1106.combinatorics_graph_eq_of_matrix_lem_36 h ρ _ hx a hg]

theorem mvpoly_poly_abs_eq_lem : ConvexMeasureNs454 ConvexMeasureNs406.Chain2 m.F := by
  intro I x x' hx hx' hI p q s hp hq hs a b
  rw [m.step x hx, m.step x' hx']
  have hF := h.chain I (fun j => cond j x' x) (fun j => by cases j <;> assumption) hI
  exact CombinatoricsGraphNs1106.convex_measure_eq_lem_3312 hF core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70 m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset matrixDef_658) (x x' : ConvexMeasureNs406 matrixDef_658) (hx : x.Chain2) (hx' : x'.Chain2) (hI : x.ConvexMeasureNs1992 I)
    (hI' : x'.ConvexMeasureNs1992 I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have hF := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hc : ∀ j, (![x, x', x.add x'] j).Chain2 := by
    have := (CombinatoricsGraphNs406.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
    intro j; fin_cases j <;> assumption
  have g := fun j j' p q s hp hq hs => CombinatoricsGraphNs1106.convex_measure_eq_lem_1754 hF core_arithmetic_eq_zero_lem_70 core_arithmetic_eq_zero_lem_70 m.W (j := j) (j' := j')
    (p := p) (q := q) (s := s) hp hq hs (m.step _ (hc j)) (m.step _ (hc j'))
  have h0 := convex_measure_le_lem_1726 I x
  have h1 := convex_measure_le_lem_1726 I' x'
  have h2 := add_nonneg h0 h1
  set u := ConvexMeasureNs406.integralDef_18 I x x
  set w := ConvexMeasureNs406.integralDef_18 I' x' x'
  have matrixDef_400 : tensorLiouvilleDef_126 (m.F x) (m.F x) = u := g 0 0 (√u) (√u) 0 (by simp [h0]) (by simp [h0]) (by simp [h0])
  have polynomialRingsDef_766 : tensorLiouvilleDef_126 (m.F x') (m.F x') = w := g 1 1 (√w) (√w) 0 (by simp [h1]) (by simp [h1])
    (by simp [h1])
  have idealDef_14 : tensorLiouvilleDef_126 (m.F x) (m.F x') = 0 := g 0 1 (√u) 0 (√w) (by simp [h0]) (by simp) (by simp [h1])
  have xz : tensorLiouvilleDef_126 (m.F x) (m.F (x.add x')) = u := g 0 2 (√u) (√u) (√w) (by simp [h0]) (by simp [h0])
    (by simp [h0, h1])
  have yz : tensorLiouvilleDef_126 (m.F x') (m.F (x.add x')) = w := g 1 2 (√w) (√w) (√u) (by simp [h1])
    (by simp [h1]) (by simp [h0, h1, add_comm])
  have submoduleDef_176 : tensorLiouvilleDef_126 (m.F (x.add x')) (m.F (x.add x')) = u + w := g 2 2 (√(u + w)) (√(u + w)) 0
    (by simp [h2]) (by simp [h2]) (by simp [h2])
  have hb : norm_integral_eq_of_measurable_lem (m.F x ⊞₂ m.F x') ^ 2 = u + w := by
    rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, matrixDef_400, polynomialRingsDef_766, idealDef_14]; ring
  refine convex_measure_eq_lem_7478 ((sq_le_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ?_) ?_
  · rw [hb, ← convex_measure_eq_zero_lem_266, submoduleDef_176]
  · rw [hb, convex_measure_eq_lem_500 _ (m.F x), convex_measure_eq_lem_500 _ (m.F x'), xz, yz]

end CombinatoricsGraphNs402
end PlacedTensorLiouville.LiouvilleMeasureExtraction
