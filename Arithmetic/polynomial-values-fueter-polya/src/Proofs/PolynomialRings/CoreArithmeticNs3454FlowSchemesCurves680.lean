module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisStruct84
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial

section Flow
variable {A : Type} [Field A] {g : ℕ}

def schemesCurvesDef_680 (D : Fin g → A → A) {m : ℕ} (a : Fin m → Fin g) (f : A) : A := (List.ofFn a).foldr (fun b x => D b x) f

def mvpolyPolySumDef_64 (D : Fin g → A → A) (f : A) (m : ℕ) : MvPolynomial (Fin g) A :=
  MvPolynomial.C ((m.factorial : A)⁻¹) *
    ∑ a : Fin m → Fin g, (∏ i, MvPolynomial.X (a i)) * MvPolynomial.C (schemesCurvesDef_680 D a f)

def cont_has_deriv_mem_of_compact_lem (D : Fin g → A → A) (f : A) : PowerSeries (MvPolynomial (Fin g) A) := PowerSeries.mk (mvpolyPolySumDef_64 D f)

def mvpolyPolyProdDef_26 (t : Fin g → A) (κ : Fin g) : A := (∏ j, ((((κ : ℕ) + 1 : ℕ) : A) - t j)) / ∏ j, (-t j)

def mvpolyPolyMatrixDef_54 (D : Fin g → A → A) (f : A) (n : ℕ) : MvPolynomial (Fin g) A :=
  (Matrix.of fun i j : Fin n => mvpolyPolySumDef_64 D f ((i : ℕ) + j + 1)).det

end Flow

section PolynomialRingsNs1714
variable {k : Type} [Field k] {g : ℕ}

def mvpolyPolyMvpolyDef_286 (v : Fin g → k) (H : MvPolynomial (Fin g) k) : (MvPolynomial (Fin g) k)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) H

def mvpolyPolyMvpolyDef_32 (n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  resultant (mvpolyPolyMvpolyDef_286 v H₁) (mvpolyPolyMvpolyDef_286 v H₂) n n

def mvpolyPolyMvpolyDef_168 {l : ℕ} (n : ℕ) (v : Fin g → k) (H₁ : MvPolynomial (Fin g) k) (H : Fin l → MvPolynomial (Fin g) k) :
    Fin (n * l) → MvPolynomial (Fin g) k :=
  fun κ => mvpolyPolyMvpolyDef_32 n v H₁ (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j)

def mvpolyPolySubmoduleDef_16 (Ω : Type) [Field Ω] [Algebra k Ω] (W : Submodule k (Fin g → k)) : Submodule Ω (Fin g → Ω) :=
  Submodule.span Ω ((fun w : Fin g → k => fun i => algebraMap k Ω (w i)) '' (W : Set (Fin g → k)))

def IsMvpolyPolyMvpolyEqPred (H : MvPolynomial (Fin g) k) (w : Fin g → k) : Prop :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H = H

end PolynomialRingsNs1714

end Arithmetic2.CoreArithmeticNs3454
