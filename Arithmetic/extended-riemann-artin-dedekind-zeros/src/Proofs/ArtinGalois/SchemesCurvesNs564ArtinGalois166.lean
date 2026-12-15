module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs30
public import Proofs.CombinatoricsGraph.CoreArithmeticNs132Sum474

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

def artinGaloisDef_166 (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def matrixLinearDef_1342 (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.MatrixLinearNs718 ^ k * V.1, V.2 - k * E.m₁)

def IsArtinGaloisLtPred58 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.artinGaloisDef_166 V then f (E.matrixLinearDef_1342 V k).1 (E.matrixLinearDef_1342 V k).2 else 0

open Classical in
def IsArtinGaloisEqZeroPred6 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.IsArtinGaloisLtPred58 f V k' = 0 then E.expDef_24 (E.matrixLinearDef_1342 V k).2 / E.P else E.expDef_24 (E.matrixLinearDef_1342 V k).2

def artinGaloisDef_1282 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  Local2.CoreArithmeticNs132.matrixDetDef (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V)

def artinGaloisDef_1208 (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  Local2.CoreArithmeticNs132.IsCombinatoricsGraphLePred6 (E.artinGaloisDef_166 V) (E.IsArtinGaloisLtPred58 f V) (E.IsArtinGaloisEqZeroPred6 f V) (E.g.β / E.sc.T) k

def sumDef_508 {ι : Type} [Fintype ι] (f : ι → ArtinGaloisNs950 L) : ArtinGaloisNs950 L := fun τ j => ∑ a, f a τ j

structure ArtinGaloisStruct502 {ι : Type} [Fintype ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ) : Prop where
  core_arithmetic_le_lem_838 : 1 ≤ n
  n_le_m : n ≤ m
  prop_fld_1832 : F ≤ m
  prop_fld_72 : (m : ℝ) ≤ E.Z
  combinatorics_graph_le_lem_680 : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  prop_fld_2128 : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.CoreArithmeticNs2718
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  prop_fld_582 : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.IsLogExpLePred8 x = E.IsLogExpLePred8 y → x = y
  sum_le_of_log_lem : ∀ V, E.sumDef_312 (sumDef_508 f) V ≤ F
  sqrt_le_lem_104 : ∀ a τ j, f a τ j ≠ 0 → E.expDef_24 (j + 1) ≤ Λ
  prop_fld_646 : (F : ℝ) * Λ / E.P ≤ E.A
  prop_fld_1696 : 0 ≤ Λ

def artinGaloisDef_298 (i : ℕ) : ℕ := (E.CoreArithmeticNs2718 - 1 - i) / E.m₁

end ArtinDedekindLSeries.SchemesCurvesNs564

end
