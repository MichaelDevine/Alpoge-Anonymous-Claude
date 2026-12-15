module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

structure CombinatoricsGraphNs232 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends ConvexMeasureReductionNs L where
  artinGaloisDef_1328 : ℝ
  m0 : ℕ
  val_fld_6436 : CoreArithmeticNs134 toConvexMeasureReductionNs artinGaloisDef_1328 m0
  matrix_linear_mem_lem_64 : IsConvexMeasureIffPred8
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, ConvexMeasureNs90 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 (digits P)
  IsMultiplicativeSpectrumPoint : Set Nat.Primes
  prop_fld_1344 : ∀ P ∈ IsMultiplicativeSpectrumPoint, CoreArithmeticNs3170 L P
  ι : ∀ P : Nat.Primes, P ∈ IsMultiplicativeSpectrumPoint → 𝓞 L →+* PrimeZmodPrimeStruct P
  prime_zmod_mem_fld : ∀ P : Nat.Primes, P ∈ IsMultiplicativeSpectrumPoint → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  prime_mem_fld : ∀ (P : Nat.Primes) (hP : P ∈ IsMultiplicativeSpectrumPoint) (n : ℕ) (a : 𝓞 L),
    (((prime_zmod_mem_fld P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = prime_zmod_mem_fld P hP n a
  prime_mem_fld_2 : ∀ (P : Nat.Primes) (hP : P ∈ IsMultiplicativeSpectrumPoint) (a : 𝓞 L), ι P hP a = (((prime_zmod_mem_fld P hP 1 a).val : ℕ) : PrimeZmodPrimeStruct P)


namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def combinatoricsGraphDef_32 : AnalyticZeroFree.CombinatoricsGraphNs232 := ⟨w.A, w.deg, w.witt_subspace_eq_of_mvpoly_poly_lem_350, w.exact, w.matrix_linear_mem_lem_64, w.core, w.digits, w.sys⟩

open Classical in
def matrix_linear_exists_lem_470 (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.IsMultiplicativeSpectrumPoint then (w.prime_zmod_mem_fld P hP n).toAddMonoidHom else 0

open Classical in
def zmodZmodDef (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.IsMultiplicativeSpectrumPoint then w.primeDef_126 ⟨⟨P, w.ι P hP⟩, w.prop_fld_1344 P hP⟩ y else 0

def convexMeasureDef_482 (P : Nat.Primes) (hP : P ∈ w.IsMultiplicativeSpectrumPoint) : CoreArithmeticNs226 L := ⟨⟨P, w.ι P hP⟩, w.prop_fld_1344 P hP⟩

abbrev artinGaloisDef_1058 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : towerBound → convexMeasureDef_696 w.D q) : towerBound → 𝓞 L := fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)

abbrev zmodDef_188 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : towerBound → convexMeasureDef_696 w.D q) (t : towerBound → 𝓞 L) : towerBound → convexMeasureDef_696 w.D q :=
  fun o => coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o) (t o)



def ArtinGaloisNs846 (ω : ConvexMeasureNs10) : Prop := ↑ω.S ⊆ w.IsMultiplicativeSpectrumPoint

def ConvexMeasureNs1418 (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : towerBound → ZMod ((P : ℕ) ^ n))
    (V : towerBound → 𝓞 L) : Prop :=
  MatrixLinearNs1134 E ∧ card_abs_prod_le_lem (fun o => E o ≠ w.matrix_linear_exists_lem_470 P n (V o)) ≤ τ

def WittSubspaceNs1054 (ω : ConvexMeasureNs10) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : towerBound → convexMeasureDef_696 w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.ConvexMeasureNs2124 ε fun P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) →
    dist (w.zmodZmodDef P x) (w.combinatoricsGraphDef_32.cone_2 P n a E) ≤ e

structure ArtinGaloisNs814 (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (towerBound → convexMeasureDef_696 w.D q) → w.W.M.F
  eqv : Eqv Y
  coreArithmeticDef_824 : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs14 (Y X)
  fix : ∀ X, MatrixLinearNs1134 X → ConvexMeasureConeNs2 X (Y X)
  approx : ∀ X, MatrixLinearNs1134 X → w.ConvexMeasureNs14 (Y X) R B e
  names : ∀ X, MatrixLinearNs1134 X → w.WittSubspaceNs1054 ω n a β X (Y X) e τ ε

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
