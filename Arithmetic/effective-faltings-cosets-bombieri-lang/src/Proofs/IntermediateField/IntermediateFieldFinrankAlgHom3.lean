module
public import Proofs.IntermediateField.IntermediateFieldKaehlerFinrankDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Module

def intermediateFieldFinrankAlgHomDef_5 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ aux_decl_802 F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def AuxNs2378 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def auxDef_3763 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K →
  ∀ O O' : ValuationSubring K, O ∈ aux_decl_802 F K → O' ∈ aux_decl_802 F K → O ≤ O' → O = O'

def AuxNs4348 : Prop := AuxNs2378 → auxDef_3763 → intermediateFieldFinrankAlgHomDef_5

end aux_sym_5167.aux_sym_9420
