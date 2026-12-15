module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisStruct84
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial IntermediateField

section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsAbsMemPred44 (t : K) : Set K := {x | ∀ O : ValuationSubring K, IsArtinGaloisMemPred28 k K O → t ∈ O → x ∈ O}

def IsAbsMemPred42 (t : K) : Set K := {x | ∀ O : ValuationSubring K, IsArtinGaloisMemPred28 k K O → t ∉ O → x ∈ O}

open Classical in
def mvpolyPolyDerivDef_20 (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0

structure ArtinGaloisNs2306 {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ IsAbsMemPred44 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ IsAbsMemPred42 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))

structure MatrixLinearStruct256 {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends ArtinGaloisNs2306 k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0

end Reduced

end Arithmetic2.CoreArithmeticNs3454
