module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisStruct84

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Module

def FinrankNcardValStruct2 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], ArtinGaloisStruct84 F K →
  ∀ t : K, Transcendental F t → ∀ a : F,
    {O ∈ IsValAbsExistsPred6 F K | t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K

def CoreArithmeticNs1358 : Prop := ∀ (K : Type) [Field K] (r : ℕ) (O : Fin r → ValuationSubring K),
  (∀ i j, i ≠ j → ¬ O i ≤ O j) → ∀ i, ∃ x : K, (O i).valuation (x - 1) < 1 ∧ ∀ j, j ≠ i → (O j).valuation x < 1

def ArtinGaloisStruct176 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], ArtinGaloisStruct84 F K →
  ∀ O O' : ValuationSubring K, O ∈ IsValAbsExistsPred6 F K → O' ∈ IsValAbsExistsPred6 F K → O ≤ O' → O = O'

def ArtinGaloisFamilyNs : Prop := CoreArithmeticNs1358 → ArtinGaloisStruct176 → FinrankNcardValStruct2

end Arithmetic2.CoreArithmeticNs3454
