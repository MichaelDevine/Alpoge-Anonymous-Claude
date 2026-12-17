import Proofs.NumberField.NumberFieldFinrankLog15
import Proofs.NumberField.NumberFieldPlaceMvpoly25

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.One (lead)
open aux_sym_5167.aux_sym_10058 (aux_sym_7889 AuxNs866)
open aux_sym_4157 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def auxDef_3356 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def placeMatrixISupDef (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def AuxNs3334 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def placeMatrixDetDef_6 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ auxDef_3356 V Φ ∧ ∀ a ∈ auxDef_3356 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      placeMatrixISupDef V (fun i => C i k) ≤ placeMatrixISupDef V a
end Defs

def AuxNs2021 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ auxDef_3356 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def numberFieldPlaceMatrixDef_37 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S →
  ∀ R : ℝ, {a | a ∈ auxDef_3356 V Φ ∧ placeMatrixISupDef V a ≤ R}.Finite

def numberFieldPlaceMatrixDef_34 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∃ C, placeMatrixDetDef_6 V Φ C

def AuxNs4426 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ placeMatrixISupDef V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < placeMatrixISupDef V a)

def numberFieldPlaceMatrixDef_35 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), placeMatrixDetDef_6 V Φ C →
  Monotone fun k => placeMatrixISupDef V (fun i => C i k)

def numberFieldPlaceMatrixDef : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∀ C, placeMatrixDetDef_6 V Φ C → ∀ k,
  placeMatrixISupDef V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * aux_sym_7889 F)

def AuxNs4773 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), AuxNs3334 V Φ S → ∀ C, placeMatrixDetDef_6 V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (placeMatrixISupDef V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * aux_sym_7889 F)

def AuxNs775 : Prop := AuxNs2021 → numberFieldPlaceMatrixDef_37
def AuxNs3289 : Prop := numberFieldPlaceMatrixDef_37 → numberFieldPlaceMatrixDef_34
def AuxNs5682 : Prop := AuxNs866 → numberFieldPlaceMatrixDef

end aux_sym_5167.AuxNs1036
