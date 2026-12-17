module
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly5

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def auxDef_7 (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def aux_decl_277 (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  algHomDef_96 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def kaehlerSubmoduleDef_2 (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def polyDef_201 (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, aux_decl_277 k K t P O → x ∈ O}

end Local

end aux_sym_5167.aux_sym_9420
