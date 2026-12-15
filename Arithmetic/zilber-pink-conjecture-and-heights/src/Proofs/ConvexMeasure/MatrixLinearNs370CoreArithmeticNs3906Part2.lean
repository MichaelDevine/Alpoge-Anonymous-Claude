module

public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370Det2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

structure CoreArithmeticNs3906 (M : ConvexMeasureNs826.{0} K) extends CoreArithmeticNs506 M where
  U : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282
  V : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282
  u : K → M.toCoreArithmeticNs170.matrixLinearDef_1282
  v : K → M.toCoreArithmeticNs170.matrixLinearDef_1282
  U_zero : U 0 = 1
  zmod_eq_zero_lem_82 : V 0 = 1
  deriv_deg_exists_of_mvpoly_poly_lem : ∀ i (l : ℕ), π i * U l = U l * π (i + l)
  prop_fld_990 : ∀ i (l : ℕ), π (i + l) * V l = V l * π i
  prop_fld_850 : ∀ α i (l : ℕ), π i * u α * π (i + l) = α ^ l • (U l * π (i + l))
  complex_analytic_eventually_lem_36 : ∀ α i j, j < i → π i * u α * π j = 0
  prop_fld_1746 : ∀ β i (l : ℕ), π (i + l) * v β * π i = β ^ l • (V l * π i)
  prop_fld_738 : ∀ β i j, i < j → π i * v β * π j = 0
  witt_subspace_eq_lem_1476 : ∀ α β, u (α + β) = u α * u β
  prop_fld_730 : ∀ α β, v (α + β) = v α * v β
  join : ∀ i, (toCoreArithmeticNs506.suppSumProdDef i).matrixLinearDef_58 (u 1) = (toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-i)).matrixLinearDef_58 (v 1)

def CoreArithmeticNs3906.CoreArithmeticNs50 (S : CoreArithmeticNs3906 M) (T : M.Sub Unit) : Prop :=
  (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T

structure ConvexMeasureNs906 (M : ConvexMeasureNs826.{0} K) extends CoreArithmeticNs3906 M where
  ρ : SpecialLinearGroup (Fin 2) K →* M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ
  sum_mem_fld_6 : ∀ α, (ρ (detDef_2 α)).1 = u α
  sum_mem_fld_2 : ∀ β, (ρ (detDef_8 β)).1 = v β
  sum_mem_fld : ∀ t : Kˣ, (ρ (detDef_24 t)).1 = toCoreArithmeticNs506.polynomial_rings_eq_lem_74 fun i => (t : K) ^ (-2 * i - 1)

def detDef_18 (s : OnePoint K) : SpecialLinearGroup (Fin 2) K :=
  s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ detDef_2

def ConvexMeasureNs906.mvpoly_poly_weighted_homog_le_lem_2 (S : ConvexMeasureNs906 M) (s : OnePoint K) : M.F := convexMeasureDef_570 (S.ρ (detDef_18 s)) S.toCoreArithmeticNs506.convexMeasureDef_8

def convexMeasureDef_578 (K : Type) [Field K] (a b : ℤ) (n : ℕ) : ℤ → K :=
  fun i => ((Ring.choose (a * i + b) n : ℤ) : K)
end PlacedTensorLiouville.MatrixLinearNs370
