import Proofs.WittSubspace.MilnorWoodPluriform

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

def FinPlaceDiscrFinrankStruct (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve g A →
  (∀ w ∉ S, GoodReduction g A w.1) → ∀ m : ℕ, 0 < m → FormsLe m (extend_2 A E) (m * finrank F E *
    (a * primeSum (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem witt_subspace_iff_lem_38 (g r : ℕ) (ε B : ℝ) : FinPlaceDiscrFinrankStruct4 g r ε B ↔ FinPlaceDiscrFinrankStruct g r (1 + ε) (1 + ε) B := by
  simp only [FinPlaceDiscrFinrankStruct4, FinPlaceDiscrFinrankStruct, mul_add (1 + ε)]

def CoreArithmeticNs2570 : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ FinPlaceDiscrFinrankStruct 2 1 a b B

def IsWittSubspaceLePred72 : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ FinPlaceDiscrFinrankStruct 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ FinPlaceDiscrFinrankStruct (2 * r - 1) r a b B

end Arithmetic2.MilnorWood.ArtinGaloisNs490
