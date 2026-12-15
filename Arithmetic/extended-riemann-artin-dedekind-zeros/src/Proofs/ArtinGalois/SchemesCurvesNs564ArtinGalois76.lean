module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : SchemesCurvesNs564 L)

def artinGaloisDef_76 (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : ConvexMeasureNs884 L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.artinGaloisDef_566 i).indicator 1 μ else 0

structure ArtinGaloisNs662 where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : ConvexMeasureNs1294 L
  S : Local2.CoreArithmeticNs3248.CoreArithmeticNs3722
  X : Local2.CoreArithmeticNs3248.CoreArithmeticNs2822 S E.w.D
  prop_fld_1336 : 1 ≤ m
  combinatorics_graph_le_lem_680 : m ≤ m'
  r_le : r ≤ m'
  prop_fld_1690 : (m' : ℝ) ≤ E.Z
  prop_fld_2122 : m' ≤ E.sc.n
  finrank_lt_of_prime_lem_2 : i < E.CoreArithmeticNs2718
  val_fld_1466 : Antitone σ
  prop_fld_866 : ∀ j, σ j ≤ E.g.β * E.Z
  prop_fld_2094 : ∀ j, r ≤ j → σ j = 0
  prop_fld_196 : ∀ j, r ≤ j → α j = 0
  witt_subspace_le_lem_304 : ∀ j, α j ≤ σ j
  prop_fld_1046 : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_24 i)
  matrix_linear_eq_lem_6592 : S.P = E.P
  prop_fld_404 : S.υ = E.υ
  r_eq : S.r = r
  artin_galois_le_lem_3760 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 v) (S.N 0)
  val_fld_4708 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 v) S.Ω
  adm : ∀ j ≤ r, ConvexMeasureNs1540 E.w E.sc m' (S.N j)
  val_fld_1712 : ConvexMeasureNs1540 E.w E.sc m' S.IsDetNormEqPred
  side : ∀ j ≤ r, E.SchemesCurvesNs40 m r (S.N j)
  val_fld_2532 : E.SchemesCurvesNs40 m r S.Ω
  core_arithmetic_le_lem_1444 : E.Υ * S.IsDetNormEqPred ≤ S.N r
  combinatorics_graph_le_lem_2790 : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.IsDetNormEqPred
  prop_fld_2048 : E.Υ * S.Ω ≤ S.IsDetNormEqPred
  top_le : S.N 0 * E.Υ ≤ E.top
  exp_le_fld_12 : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace ArtinGaloisNs662

variable {E} (F : E.ArtinGaloisNs662)

def B : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 F.v) (F.S.N 0) (F.X.X 0)

def IsCoreArithmeticPropPred2 : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 F.v) F.S.Ω F.X.IsAbsLePred26

def e (j : ℕ) : ConvexMeasureNs884 L := E.artinGaloisDef_76 F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.artinGaloisDef_610 * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def artinGaloisDef_1102 : E.w.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (F.X.X' j)

def polyMatrixProdDef : E.w.W.M.F := E.prodDef_2 F.σ F.r F.X.IsAbsLePred26 ⊞₂ (F.σ 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W F.X.V

end ArtinGaloisNs662

end ArtinDedekindLSeries.SchemesCurvesNs564

end
