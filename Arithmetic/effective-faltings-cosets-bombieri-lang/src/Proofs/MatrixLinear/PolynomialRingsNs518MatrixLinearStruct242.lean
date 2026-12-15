module
public import Proofs.PolynomialRings.PolynomialRingsNs518MvpolyPolyTot
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def MatrixLinearStruct242 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.mvpolyPolyMvpolyDef_16 i e) = (f.lift^[i] x) e

def MatrixLinearStruct82 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (i : ℕ) (e : Fin 2), (f.mvpolyPolyMvpolyDef_16 i e).IsHomogeneous (δ ^ i)

def MatrixLinearStruct98 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.mvpolyPolyMvpolyDef_16 i e) = 0) → x = 0

def MatrixLinearNs1094 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def MvpolyPolyPrimeStruct14 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def MatrixLinearStruct300 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.mvpolyPolyProdDef_40 j a).IsHomogeneous (δ ^ j - 1)

def IsMatrixLinearEqPred1246 : Prop := MatrixLinearStruct82 → MatrixLinearStruct300

def LinIndepStruct4 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.mvpolyPolyProdDef_40 j)

def IsMatrixLinearEqPred684 : Prop :=
  MatrixLinearStruct82 → MatrixLinearStruct98 → MatrixLinearNs1094 → MvpolyPolyPrimeStruct14 → MatrixLinearStruct300 →
    LinIndepStruct4

def MvpolyPolyStruct272 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → IsAbelianHeightsNeZeroPred70 x → (∀ b, eval (x b) P = 0) → P = 0

def MvpolyPolyLinIndepStruct12 : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → IsAbelianHeightsNeZeroPred70 x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def IsMatrixLinearEqPred1010 : Prop := MvpolyPolyStruct272 → MvpolyPolyLinIndepStruct12

end Arithmetic2.PolynomialRingsNs518
