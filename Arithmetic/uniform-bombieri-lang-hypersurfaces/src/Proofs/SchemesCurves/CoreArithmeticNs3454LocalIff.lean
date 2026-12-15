module
public import Proofs.MatrixLinear.CoreArithmeticNs3454ReducedAbsMemPred44

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsValIffPred (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def IsPolynomialRingsEqPred4 (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  IsArtinGaloisMemPred28 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def IsSubmoduleAbsExistsPred64 (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def IsAbsMemPred52 (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, IsPolynomialRingsEqPred4 k K t P O → x ∈ O}

end Local

end Arithmetic2.CoreArithmeticNs3454
