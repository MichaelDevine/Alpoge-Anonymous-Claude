module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Module

section Curves
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure ArtinGaloisStruct84 : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def IsArtinGaloisMemPred28 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def ArtinGaloisRegularNs (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def IsArtinGaloisEqPred1176 (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, IsArtinGaloisMemPred28 F K O → ArtinGaloisRegularNs F K O s

def genus : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | IsArtinGaloisEqPred1176 F K s})

def IsValAbsExistsPred6 : Set (ValuationSubring K) :=
  {O | IsArtinGaloisMemPred28 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end Curves

end Arithmetic2.CoreArithmeticNs3454
