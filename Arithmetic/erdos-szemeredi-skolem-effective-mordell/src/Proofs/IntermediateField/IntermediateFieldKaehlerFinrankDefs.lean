module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Module

section AuxNs6255
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure IntermediateFieldAlgHomStruct : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def algHomDef_96 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def AuxNs2595 (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def auxDef_7682 (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, algHomDef_96 F K O → AuxNs2595 F K O s

def aux_sym_2928 : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | auxDef_7682 F K s})

def aux_decl_802 : Set (ValuationSubring K) :=
  {O | algHomDef_96 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end AuxNs6255

end aux_sym_5167.aux_sym_9420
