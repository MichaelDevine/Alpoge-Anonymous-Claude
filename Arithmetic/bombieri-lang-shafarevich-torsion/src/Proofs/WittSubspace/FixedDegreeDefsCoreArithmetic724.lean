import Proofs.CoreArithmetic.AllDegreesFormFinrankLog14
import Proofs.WittSubspace.OneLead

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.One (lead)
open Arithmetic2.AllDegreesForm (finrankLogDef_14 WittSubspaceNs136)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def coreArithmeticDef_724 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def infPlaceFinPlaceMatrixDef (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def CoreArithmeticNs1966 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def IsFinPlaceMatrixPropPred4 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ coreArithmeticDef_724 V Φ ∧ ∀ a ∈ coreArithmeticDef_724 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      infPlaceFinPlaceMatrixDef V (fun i => C i k) ≤ infPlaceFinPlaceMatrixDef V a
end Defs

def WittSubspaceNs328 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ coreArithmeticDef_724 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def FinPlaceMatrixAbsStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S →
  ∀ R : ℝ, {a | a ∈ coreArithmeticDef_724 V Φ ∧ infPlaceFinPlaceMatrixDef V a ≤ R}.Finite

def FinPlaceMatrixStruct4 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S → ∃ C, IsFinPlaceMatrixPropPred4 V Φ C

def WittSubspaceNs758 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ infPlaceFinPlaceMatrixDef V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < infPlaceFinPlaceMatrixDef V a)

def FinPlaceMatrixMonoStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), IsFinPlaceMatrixPropPred4 V Φ C →
  Monotone fun k => infPlaceFinPlaceMatrixDef V (fun i => C i k)

def FinPlaceMatrixExpStruct : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S → ∀ C, IsFinPlaceMatrixPropPred4 V Φ C → ∀ k,
  infPlaceFinPlaceMatrixDef V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * finrankLogDef_14 F)

def WittSubspaceNs832 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), CoreArithmeticNs1966 V Φ S → ∀ C, IsFinPlaceMatrixPropPred4 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (infPlaceFinPlaceMatrixDef V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * finrankLogDef_14 F)

def WittSubspaceNs126 : Prop := WittSubspaceNs328 → FinPlaceMatrixAbsStruct
def MatrixLinearNs1308 : Prop := FinPlaceMatrixAbsStruct → FinPlaceMatrixStruct4
def WittSubspaceNs998 : Prop := WittSubspaceNs136 → FinPlaceMatrixExpStruct

end Arithmetic2.FixedDegree
