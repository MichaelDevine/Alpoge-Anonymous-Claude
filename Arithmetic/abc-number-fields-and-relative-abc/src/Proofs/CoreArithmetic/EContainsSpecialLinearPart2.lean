import Proofs.CoreArithmetic.CoreArithmeticWindowsNsWindowsCoreArithmeticLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786

structure ContainsSpecialLinear (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  log_le_lem_222 : Real.log J ≤ t
  combinatorics_graph_le_lem_480 : 20 ≤ J
  prop_fld_530 : 20 ≤ b
  prop_fld_270 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  prop_fld_1246 : t ^ C ≤ J
  prop_fld_18 : t ^ (10 * (b + 30)) ≤ J

structure CombinatoricsGraphNs232 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.IsLogLePred30 c₀
  val_fld_6034 : ContainsSpecialLinear n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n
  val_fld_4452 : ConvexMeasureNs1294 d b C J (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred J) (Real.log J ^ b)) ζ
  coreArithmeticDef_1396 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    MatrixLinearNs1650.CoreArithmeticWindowsNs.ConvexMeasureNs1612 (IsConvexMeasureLePred J) (core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred J) (Real.log J ^ b)) (IsConvexMeasureLePred94 b J)
        (ζ' P) (ζ P)

namespace CombinatoricsGraphNs232
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}
def t (W : CombinatoricsGraphNs232 d n) : ℝ := Real.log W.J
def Λ (W : CombinatoricsGraphNs232 d n) : Finset ℝ := core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred W.J) (Real.log W.J ^ W.b)
end CombinatoricsGraphNs232

def MatrixLinearNs2180 : ℝ := 10 ^ 30
def matrix_linear_mem_of_mvpoly_poly_lem_134 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) (n : ℕ) : Filter (CombinatoricsGraphNs232 d n) := Filter.principal {W | MatrixLinearNs2180 ≤ W.t}

class AbelianHeightsNs314 (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end Arithmetic2.E
