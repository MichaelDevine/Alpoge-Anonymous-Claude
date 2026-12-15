module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs50
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleData2
public import Mathlib.NumberTheory.NumberField.House

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_lem_1964 : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def height_2 (y : h.W.M.F) : ℝ := -∫ a, h.sumDef_304 (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.ConvexMeasureReductionNs2 y
  mean : y.integrable_integral_eq_of_tendsto_lem = 0
  range : MatrixLinearNs370.ConvexMeasureExactNs y R
  ht : h.height_2 y ≤ B

def ConvexMeasureNs14 (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

structure ConvexMeasureNs where
  supp : Finset (CoreArithmeticNs226 L)
  n : ∀ p : CoreArithmeticNs226 L, (h.norm_iff_lem p).T.toConvexMeasureNs1682.X
  convex_measure_eq_lem_7024 : ∀ p, (h.norm_iff_lem p).convex_measure_eq_lem_7024 (n p) = 0

def logSumDef_14 (ν : h.ConvexMeasureNs) (y : h.W.M.F) : ℝ :=
  h.height_2 y - ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p)

structure ArtinGaloisNs1830 (k : ℕ) extends ConvexMeasureNs2026.Data2 h.W.M k where
  submoduleZmodDef_2 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (submoduleZmodDef_2 v)
  one : ∀ v, (submoduleZmodDef_2 v).det = 1
  fin : ∀ v, h.ConvexMeasureReductionNs2 (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((submoduleZmodDef_2 v i j : 𝓞 L) : L) ≤ H

def ArtinGaloisNs1830.ArtinGaloisNs1788 {h : ConvexMeasureReductionNs L} {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : CoreArithmeticNs226 L) (E' : ConvexMeasureNs2026.Data2 (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.submoduleZmodDef_2 v).map p.1.ι) ∧ (∀ v, E'.z v = h.primeDef_126 p (E.z v)) ∧ E'.R = E.R

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
