module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ModulesCoreArithmeticNs3798
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraph636
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart43
public import Proofs.MatrixLinear.WittSubspaceNs122FramesWittSubspace454
import Proofs.MatrixLinear.ConvexMeasureNs878ShiftZmodEq748Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 ConvexMeasureNs450
variable {p : ℕ} [Fact p.Prime]

open Classical in
def zmodPrimeDef_12 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (ZMod p)) :=
  {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
open Classical in
def IsCoreArithmeticExistsPred22 {α : Type} (a b c : α) (v : OnePoint (AlgClosureLoc6 p)) : α :=
  if v = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) then a
  else if v = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) then b else c

theorem zmod_eq_lem_362 :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) :=
  congrArg Option.some (map_zero _)

theorem zmod_eq_lem_840 :
    linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) :=
  congrArg Option.some (map_one _)

private theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p OnePoint.infty = OnePoint.infty := rfl

theorem card_eq_lem_592 : primeDef_168 p = (zmodPrimeDef_12 p).map (linear_recurrence_le_lem p) := by
  ext v; simp [primeDef_168, zmodPrimeDef_12, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088, eq_comm]

theorem card_sum_mem_lem_6 : (zmodPrimeDef_12 p).card = 3 := by simp [zmodPrimeDef_12]

theorem sum_zmod_eq_lem_40 {α : Type} [AddCommMonoid α] (a b c : α) :
    ∑ v ∈ primeDef_168 p, IsCoreArithmeticExistsPred22 a b c v = a + b + c := by
  simp [primeDef_168, IsCoreArithmeticExistsPred22, Finset.sum_insert, add_assoc]

abbrev IsConvexMeasureEqPred148 (j : ℕ) (s : OnePoint (ZMod p)) : ArtinGaloisStruct14 p := ConvexMeasureNs450.matrixDef_2 (1 : MatrixLinearNs806 p j) s

variable {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} [W.IsDense]

def MatrixLinearNs1560 (O : ConvexMeasureNs1798 D η l G) (g : MatrixLinearNs806 p j) (γ : ℝ → ℝ≥0) (w : ArtinGaloisStruct14 p × ℝ≥0 × ℝ≥0) (u : W.M.F) :
    Prop :=
  w.1 ≠ 0 ∧ MatrixLinearNs606 G g (Finsupp.single 0 (w.2.1 : ℝ) + Finsupp.single 1 (w.2.2 : ℝ)) u ∧
    O.matrixLinearDef_1292 u = O.Z.F γ w.1 ⊞₂ w.2.2 • O.G' (matrix_linear_exists_lem g 1) ⊞₂ w.2.1 • O.G' (matrix_linear_exists_lem g 0)

def Plane (g : MatrixLinearNs806 p j) : Prop := ConvexMeasureNs878.IsMultiplicativeSpectrumPoint g {0, 1} = ConvexMeasureNs878.IsMultiplicativeSpectrumPoint 1 {0, 1}

variable {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {c : ℝ≥0}
  {γ : ℝ → ℝ≥0} {q : ConvexMeasureNs1340 W (j + 1)} {g : MatrixLinearNs806 p j}
include h hG

theorem combinatorics_graph_eq_lem_484 (hq : O.Lift c γ q) (g : MatrixLinearNs806 p j) :
    MatrixLinearNs1560 O g γ (zmodZmodDef_66 (matrix_linear_exists_lem g 0), c, 0) (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))) := by
  refine ⟨ConvexMeasureNs878.matrix_linear_ne_zero_lem_426 g 0, by simpa using hq.integral_eq_lem_192 h hG g 0, ?_⟩
  rw [hq.convex_measure_eq_lem_4662 h hG (ConvexMeasureNs878.matrix_linear_ne_zero_lem_426 g 0), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, convex_measure_eq_lem_5090]

theorem combinatorics_graph_eq_lem_1062 (hq : O.Lift c γ q) (g : MatrixLinearNs806 p j) :
    MatrixLinearNs1560 O g γ (zmodZmodDef_66 (matrix_linear_exists_lem g 1), 0, c) (q (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) := by
  refine ⟨ConvexMeasureNs878.matrix_linear_ne_zero_lem_426 g 1, by simpa using hq.integral_eq_lem_192 h hG g 1, ?_⟩
  rw [hq.convex_measure_eq_lem_4662 h hG (ConvexMeasureNs878.matrix_linear_ne_zero_lem_426 g 1), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, convex_measure_eq_lem_5090]

theorem combinatorics_graph_iff_lem_70 (hg : Plane g) : V' O g = V' O 1 := by
  rw [V', V', ConvexMeasureNs878.measurable_eq_lem_178 O h hG g zero_ne_one, ConvexMeasureNs878.measurable_eq_lem_178 O h hG 1 zero_ne_one,
    matrix_linear_eq_of_submodule_zmod_lem h hG g 1 _ _ hg]

theorem combinatorics_graph_iff_lem_260 (hg : Plane g) {u : W.M.F} : MatrixLinearNs606 G g (convexMeasureDef_406 c) u ↔ MatrixLinearNs606 G 1 (convexMeasureDef_406 c) u := by
  rw [convexMeasureDef_406, ← ConvexMeasureNs878.matrix_linear_eq_lem_12558 zero_ne_one]
  exact ⟨ConvexMeasureNs878.matrix_linear_mem_lem_2004 h hG hg, ConvexMeasureNs878.matrix_linear_mem_lem_2004 h hG hg.symm⟩

theorem combinatorics_graph_eq_lem_2814 (hq : O.Lift c γ q) (hg : Plane g) (s) :
    MatrixLinearNs1560 O g γ (IsConvexMeasureEqPred148 j s, c, c) (zmodDef_82 q (fun E => c • G.up (j + 1) E) 1 s) := by
  obtain ⟨mem, matrixLinearDef_1292⟩ := convex_measure_eq_lem_6490 h hG hq 1 s
  refine ⟨convex_measure_ne_zero_lem_134 1 s, (combinatorics_graph_iff_lem_260 h hG hg).2 mem, ?_⟩
  rw [matrixLinearDef_1292, ← combinatorics_graph_iff_lem_70 h hG hg]
  exact (IsCoreArithmeticEqPred2 O h hG g).shift (convex_measure_eq_lem_7208 O h hG g hq.convex_measure_ne_zero_lem_166 (convex_measure_ne_zero_lem_134 1 s)).1 c

def zmodDef_154 (O : ConvexMeasureNs1798 D η l G) (γ : ℝ → ℝ≥0) (s : OnePoint (AlgClosureLoc6 p)) : O.T.N.F :=
  convexMeasureDef_844 p (primeDef_168 p)
    (fun v => O.Z.F γ (IsCoreArithmeticExistsPred22 (IsConvexMeasureEqPred148 j (0 : ZMod p)) (IsConvexMeasureEqPred148 j (1 : ZMod p)) (IsConvexMeasureEqPred148 j OnePoint.infty) v)) s

omit h hG [W.IsDense] in
theorem abs_eq_of_zmod_lem_6 (s : OnePoint (ZMod p)) : zmodDef_154 O γ (linear_recurrence_le_lem p s) = polynomial_rings_prop_of_mvpoly_poly_lem_412 O γ 1 (zmodPrimeDef_12 p) s := by
  rw [zmodDef_154, card_eq_lem_592, combinatorics_graph_eq_of_zmod_lem_26]
  refine convex_measure_eq_lem_7684 _ s fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [zmodPrimeDef_12, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp [IsCoreArithmeticExistsPred22, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]

theorem polynomial_rings_mem_of_has_deriv_deriv_lem (hγ : ConvexMeasureNs1140 p γ) (hg : Plane g) {a₀ a₁ a₂ b₀ b₁ b₂ e : ℝ≥0} {u₀ u₁ tensorLiouvilleDef_56 : W.M.F}
    (h₀ : MatrixLinearNs1560 O g γ (IsConvexMeasureEqPred148 j (0 : ZMod p), a₀, b₀) u₀) (h₁ : MatrixLinearNs1560 O g γ (IsConvexMeasureEqPred148 j (1 : ZMod p), a₁, b₁) u₁)
    (h₂ : MatrixLinearNs1560 O g γ (IsConvexMeasureEqPred148 j OnePoint.infty, a₂, b₂) tensorLiouvilleDef_56) (ha : a₀ + a₁ + a₂ = e)
    (hb : b₀ + b₁ + b₂ = e)
    {s : OnePoint (AlgClosureLoc6 p)} (hs : s ∉ primeDef_168 p ∨ ∃ t, linear_recurrence_le_lem p t = s) :
    convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 u₀ u₁ tensorLiouvilleDef_56) s ∈ IsAbsExistsPred384 G 1 ∧
      O.matrixLinearDef_1292 (convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 u₀ u₁ tensorLiouvilleDef_56) s) = zmodDef_154 O γ s ⊞₂ e • V' O 1 := by
  have T := IsCoreArithmeticEqPred2 O h hG g
  have coeff_eq_lem_556 : ∀ v ∈ primeDef_168 p, MatrixLinearNs1560 O g γ (IsCoreArithmeticExistsPred22 (IsConvexMeasureEqPred148 j (0 : ZMod p)) (IsConvexMeasureEqPred148 j (1 : ZMod p))
      (IsConvexMeasureEqPred148 j OnePoint.infty) v, IsCoreArithmeticExistsPred22 a₀ a₁ a₂ v, IsCoreArithmeticExistsPred22 b₀ b₁ b₂ v) (primeDef_210 u₀ u₁ tensorLiouvilleDef_56 v) := by
    simp only [primeDef_168, Finset.mem_insert, Finset.mem_singleton]
    rintro v (rfl | rfl | rfl) <;> simpa [IsCoreArithmeticExistsPred22, primeDef_210]
  have h_lt_hyp_1158 := fun v core_arithmetic_eq_lem_15176 => convex_measure_eq_lem_7208 O h hG g hγ (coeff_eq_lem_556 v core_arithmetic_eq_lem_15176).1
  have hz : ∀ v ∈ primeDef_168 p, MatrixLinearNs606 G g (Finsupp.single 0 ((IsCoreArithmeticExistsPred22 a₀ a₁ a₂ v : ℝ≥0) : ℝ) +
      Finsupp.single 1 ((IsCoreArithmeticExistsPred22 b₀ b₁ b₂ v : ℝ≥0) : ℝ)) (primeDef_210 u₀ u₁ tensorLiouvilleDef_56 v) :=
    fun v core_arithmetic_eq_lem_15176 => (coeff_eq_lem_556 v core_arithmetic_eq_lem_15176).2.1
  have sum := sum_mem_lem_650 h hG hz s
  rw [Finset.sum_add_distrib, ← Finsupp.single_finsetSum, ← Finsupp.single_finsetSum,
    ← NNReal.coe_sum, ← NNReal.coe_sum, sum_zmod_eq_lem_40, sum_zmod_eq_lem_40, ha, hb] at sum
  refine ⟨MatrixLinearNs606.convex_measure_mem_lem_182 ((combinatorics_graph_iff_lem_260 h hG hg).1 sum), ?_⟩
  rw [card_eq_lem_592] at hz hs
  rw [card_eq_lem_592,
    hs.elim (combinatorics_graph_eq_of_card_zmod_lem h hG O card_sum_mem_lem_6.ge hz) fun ⟨t, e⟩ => e ▸ combinatorics_graph_eq_of_zmod_lem_148 h hG O hz t,
    ← card_eq_lem_592, convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => (coeff_eq_lem_556 v core_arithmetic_eq_lem_15176).2.2,
    core_arithmetic_prop_of_zmod_lem_44 T.prop_fld_1174 (fun v core_arithmetic_eq_lem_15176 => .box T.prop_fld_1174 (h_lt_hyp_1158 v core_arithmetic_eq_lem_15176).1 (T.keep.smul _)),
    core_arithmetic_prop_of_zmod_lem_44 T.prop_fld_1302 (fun v core_arithmetic_eq_lem_15176 => (h_lt_hyp_1158 v core_arithmetic_eq_lem_15176).2), sum_zmod_eq_lem_40, sum_zmod_eq_lem_40, ha, hb, ← combinatorics_graph_iff_lem_70 h hG hg]
  exact (T.shift (combinatorics_graph_prop_lem_636 T.prop_fld_1174 (fun v core_arithmetic_eq_lem_15176 => (h_lt_hyp_1158 v core_arithmetic_eq_lem_15176).1) s) e).symm

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs196
