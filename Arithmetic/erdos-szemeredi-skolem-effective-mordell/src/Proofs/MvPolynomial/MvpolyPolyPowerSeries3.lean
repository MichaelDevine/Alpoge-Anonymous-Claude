module
public import Proofs.IntermediateField.IntermediateFieldKaehlerFinrankDefs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial

section Flow
variable {A : Type} [Field A] {g : ℕ}

def listDef_78 (D : Fin g → A → A) {m : ℕ} (a : Fin m → Fin g) (f : A) : A := (List.ofFn a).foldr (fun b x => D b x) f

def mvpolySumProdDef_2 (D : Fin g → A → A) (f : A) (m : ℕ) : MvPolynomial (Fin g) A :=
  MvPolynomial.C ((m.factorial : A)⁻¹) *
    ∑ a : Fin m → Fin g, (∏ i, MvPolynomial.X (a i)) * MvPolynomial.C (listDef_78 D a f)

def aux_decl_104 (D : Fin g → A → A) (f : A) : PowerSeries (MvPolynomial (Fin g) A) := PowerSeries.mk (mvpolySumProdDef_2 D f)

def prodDef_26 (t : Fin g → A) (κ : Fin g) : A := (∏ j, ((((κ : ℕ) + 1 : ℕ) : A) - t j)) / ∏ j, (-t j)

def mvpolyMatrixDetDef_11 (D : Fin g → A → A) (f : A) (n : ℕ) : MvPolynomial (Fin g) A :=
  (Matrix.of fun i j : Fin n => mvpolySumProdDef_2 D f ((i : ℕ) + j + 1)).det

end Flow

section AuxNs5078
variable {k : Type} [Field k] {g : ℕ}

def auxDef_9124 (v : Fin g → k) (H : MvPolynomial (Fin g) k) : (MvPolynomial (Fin g) k)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) H

def mvpolyPolyDef_3 (n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  resultant (auxDef_9124 v H₁) (auxDef_9124 v H₂) n n

def mvpolySumDef_22 {l : ℕ} (n : ℕ) (v : Fin g → k) (H₁ : MvPolynomial (Fin g) k) (H : Fin l → MvPolynomial (Fin g) k) :
    Fin (n * l) → MvPolynomial (Fin g) k :=
  fun κ => mvpolyPolyDef_3 n v H₁ (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j)

def submoduleAlgHomDef_8 (Ω : Type) [Field Ω] [Algebra k Ω] (W : Submodule k (Fin g → k)) : Submodule Ω (Fin g → Ω) :=
  Submodule.span Ω ((fun w : Fin g → k => fun i => algebraMap k Ω (w i)) '' (W : Set (Fin g → k)))

def mvpolyAevalDef_5 (H : MvPolynomial (Fin g) k) (w : Fin g → k) : Prop :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H = H

end AuxNs5078

end aux_sym_5167.aux_sym_9420
