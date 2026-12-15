module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ModulesCoreArithmeticNs3798
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic1216Part3
import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod180

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} [W.IsDense] {η l : ℝ}

def zmodZmodDef_26 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  primeDef_210 (x X) (x (fun ω => X ω + Y ω) ⊞₂ y Y) (x Y)
def zmodZmodDef_190 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) : OnePoint (AlgClosureLoc6 p) → W.M.F :=
  primeDef_210 (x X ⊞₂ y Y) (x fun ω => X ω + Y ω) (x Y)
def zmodZmodDef_252 {n : ℕ} (x y : ConvexMeasureNs1340 W n) (X Y : towerBound → ZMod (p ^ n)) (s : ZMod p) : W.M.F :=
  (x X ⊞₂ x Y) ⊞₂ (x (fun ω => X ω + (s.val : ZMod (p ^ n)) * Y ω) ⊞₂ y Y)

omit [W.IsDense] in
private theorem core_arithmetic_eq_lem_8818 (σ : convexMeasureDef_312) (a b c : W.M.F) (v : OnePoint (AlgClosureLoc6 p)) :
    σ • primeDef_210 a b c v = primeDef_210 (σ • a) (σ • b) (σ • c) v := by
  unfold primeDef_210; split_ifs <;> rfl
theorem core_arithmetic_prop_of_zmod_lem_6 (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (L : WittSubspaceNs138 D η l) (j : ℕ)
    {X Y : towerBound → ZMod (p ^ (j + 1))}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) :
    let x := ConvexMeasureNs1340.mul (lo η l).toNNReal (L.G (j + 1))
    let y := ConvexMeasureNs1340.mul (lo η l).toNNReal ((L.G j).up (j + 1))
    submoduleDef p (primeDef_168 p) (zmodZmodDef_26 x y X Y) = submoduleDef p (primeDef_168 p) (zmodZmodDef_190 x y X Y) ∧
      ∀ s : ZMod p, dist (convexMeasureDef_844 p (primeDef_168 p) (zmodZmodDef_26 x y X Y) (linear_recurrence_le_lem p s)) (zmodZmodDef_252 x y X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * absDef_16 η := by
  intro x y
  obtain ⟨O, val_fld_2938, -⟩ := L.step j
  have hG := L.good j
  have hq := val_fld_2938.smul h hG (lo η l).toNNReal
  rw [mul_one] at hq
  have hP := ConvexMeasureNs878.matrix_linear_eq_lem_14012 (1 : MatrixLinearNs806 p j) zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := MatrixLinearNs1134.combinatorics_graph_eq_lem_380 hP hE
  have hy (E) (h_exp_le_hyp_114 : MatrixLinearNs1134 E) :
      σ • ((lo η l).toNNReal • (L.G j).up (j + 1) E) = y (convex_measure_eq_lem_1760 σ E) := by
    rw [smul_comm, ConvexMeasureNs450.convex_measure_eq_lem_248 h hG σ E h_exp_le_hyp_114]
  have uS (s) := (matrix_linear_prop_of_zmod_lem_22 (p := p) hP s).1
  have uXY : MatrixLinearNs1134 fun ω => CoreArithmeticNs196.zmodDef_180 p j ω + CoreArithmeticNs196.zmodDef_270 p j ω := (hP.matrix_linear_eq_lem_2346 id).computable_eq_lem_10
  refine ⟨CoreArithmeticNs196.combinatorics_graph_eventually_lem_26 fun s hs => ?_, fun s => ?_⟩
  on_goal 2 =>
    have := CoreArithmeticNs196.core_arithmetic_prop_of_zmod_lem_4 h hG hq s
    dsimp only at this
    rw [← _root_.dist_smul σ] at this
  on_goal 1 =>
    obtain ⟨a1, a2⟩ := CoreArithmeticNs196.core_arithmetic_prop_lem_2046 h hG hq (Or.inl hs)
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := CoreArithmeticNs196.core_arithmetic_prop_lem_1914 h hG hq (Or.inl hs)
    have := congrArg (σ • ·) (O.zmod_eq_lem_280 h hG a1 mvpoly_poly_eq_lem_1986 (a2.trans polynomial_rings_eq_lem_4406.symm))
  all_goals
    simp only [CoreArithmeticNs196.combinatorics_graph_eq_lem_5756, core_arithmetic_eq_lem_8818, convex_measure_eq_lem_3814, ConvexMeasureNs450.zmodDef_82, convexMeasureDef_462, hq.convex_measure_eq_lem_1910.eqv σ _ hP.computable_eq_lem_10,
      hq.convex_measure_eq_lem_1910.eqv σ _ hP.snd, hy _ hP.snd, hq.convex_measure_eq_lem_1910.eqv σ _ uXY, hq.convex_measure_eq_lem_1910.eqv σ _ (uS _).computable_eq_lem_10,
      hy _ (uS _).snd] at this
    exact this
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
