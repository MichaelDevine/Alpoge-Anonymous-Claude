module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

def IsBijZmodEqPred (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := zmodZmodDef_58 p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((zmodZmodDef_58 p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show zmodZmodDef_58 p 0 x = (x.val : ZMod p) by simp [zmodZmodDef_58], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show zmodZmodDef_58 p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show zmodZmodDef_58 p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [zmodZmodDef_58],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem zmod_eq_lem_938 (x : ZMod (p ^ 1)) : zmodZmodDef_58 p 0 x = (x.cast : ZMod p) := by
  simp [zmodZmodDef_58, ZMod.natCast_val]

theorem zmod_eq_lem_470 (a b : ZMod (p ^ 1)) (c : ℕ) :
    zmodZmodDef_58 p 0 (a - (c : ZMod (p ^ 1)) * b) = zmodZmodDef_58 p 0 a - (c : ZMod p) * zmodZmodDef_58 p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [zmod_eq_lem_938, zmod_eq_lem_938, zmod_eq_lem_938, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem combinatorics_graph_subset_lem_4 {E : towerBound → ZMod (p ^ 1)} (h : MatrixLinearNs1134 E) : MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ E) :=
  convex_measure_eq_lem_4042 h (IsBijZmodEqPred p)

theorem matrix_linear_eq_lem_556 {E E₀ : towerBound → ZMod (p ^ 1)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ E) (zmodZmodDef_58 p 0 ∘ E₀)) :=
  convex_measure_eq_lem_4042 h ((IsBijZmodEqPred p).prodCongr (IsBijZmodEqPred p))

private def mvpolyPolyDef_60 (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem core_arithmetic_eq_lem_11714 {a b : towerBound → ZMod p} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 a b)) (c : ZMod p) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => a ω - c * b ω) b) :=
  convex_measure_eq_lem_4042 h (mvpolyPolyDef_60 c)

end AnalyticZeroFree
