import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12

open NumberField Height MvPolynomial Module

def zmodZmodDef_22 {F : Type} [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (p : Fin 3 × Fin 3) :
    MvPolynomial (Fin 3) F :=
  pderiv p.1 G * (if p.1 ∈ Λ then X p.1 else 1) * X p.2 ^ (Λ.erase p.1).card

def MatrixLinearNs518 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z : Fin 3 → F) (q : ℕ)
    (y : Fin q → Fin 3 → F), G.IsHomogeneous N → IsDerivMvpolyPolyExistsPred Λ G → eval z G = 0 →
    (∀ j, ConvexMeasureConeNs6 (fun _ : Unit => G) z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → Fin 3 → F) →
    q ≤ 1

def MatrixLinearNs386 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F),
    G.IsHomogeneous N → IsDerivMvpolyPolyExistsPred Λ G → eval z G = 0 → ConvexMeasureConeNs6 (fun _ : Unit => G) z y →
    LinearIndependent F ![z, y] → ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • fun i => eval z (pderiv i G)

def PolynomialRingsNs1228 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [CharZero F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → IsDerivMvpolyPolyExistsPred Λ G → (∀ p, (zmodZmodDef_22 Λ G p).IsHomogeneous (N - 1 + Λ.card)) ∧
      ∀ t : Fin 3 → AlgebraicClosure F, (∀ p, aeval t (zmodZmodDef_22 Λ G p) = 0) → t = 0

def MvpolyPolyLogHeightStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F) (z y : Fin 3 → F) (c : F),
    c ≠ 0 → (∀ l ∈ Λ, z l ≠ 0) → crossProduct z y = c • (fun i => eval z (pderiv i G)) →
    logHeight (fun p => eval z (zmodZmodDef_22 Λ G p)) ≤ logHeightDef_8 (Λ : Set (Fin 3)) z (fun _ : Fin 1 => y)

def AbelianHeightsNs120 : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F] (Λ : Finset (Fin 3)) (G : MvPolynomial (Fin 3) F), 0 < N →
    G.IsHomogeneous N → coeffHeight (zmodZmodDef_22 Λ G) ≤ coeffHeight (fun _ : Unit => G) + finrank ℚ F * Real.log N

def AbelianHeightsNs182 : Prop :=
  IsMvpolyPolyLogHeightEqZeroPred2 → MatrixLinearNs518 → MatrixLinearNs386 → PolynomialRingsNs1228 → MvpolyPolyLogHeightStruct4 → AbelianHeightsNs120 → IsMvpolyPolyLogHeightNeZeroPred2

end Arithmetic2.AbelianHeightsStateNs.CoreArithmeticNs12
