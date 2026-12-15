import Proofs.ArtinGalois.FieldArtinGaloisExists

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
open Genus Genus.PolynomialRingsNs50
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs)

def ArtinGaloisNs2500 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def WittSubspaceWeightsNs : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (IsSubmoduleCoeffWittLtPred k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def IdealFinrankSubmoduleStruct : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  CoreArithmeticEchelonNs g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def IsMatrixMatrixEqPred : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), CoreArithmeticEchelonNs g A → IsIntegrallyClosed A → ArtinGaloisNs2500 j A →
    IsFinrankEventuallyPred k K g ∧ (∃ t, (j t).order = 1) ∧ regularOff j = A

def FinPlaceStruct16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → IsPointedCurve g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), IsFinrankEventuallyPred F K g ∧ (∃ t, (j t).order = 1) ∧
    regularOff j = A ∧ ∀ w : FinitePlace F, GoodReduction g A w.1 → IsFinrankSurjAbsIffPred K g w.1

def PolynomialRingsNs1688 : Prop := ArtinGaloisNs8 → WittSubspaceWeightsNs

def IsArtinGaloisEqPred1640 : Prop := ConvexMeasureNs20 → IdealFinrankSubmoduleStruct

def IsCoreArithmeticEqPred968 : Prop := ConvexMeasureNs20 → ArtinGaloisNs8 → WittSubspaceNs188 → WittSubspaceWeightsNs → IdealFinrankSubmoduleStruct → IsMatrixMatrixEqPred

structure WittSubspaceNs1034 : Prop where
  slope : PolynomialRingsNs1688
  val_fld_2660 : IsArtinGaloisEqPred1640
  schemes_curves_prop_lem_330 : IsCoreArithmeticEqPred968

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (c : ConvexMeasureNs20) (l : ArtinGaloisNs8) (p : WittSubspaceNs188) :
    IsMatrixMatrixEqPred := by
  have slope := s.slope l
  have val_fld_2660 := s.val_fld_2660 c
  have schemes_curves_prop_lem_330 := s.schemes_curves_prop_lem_330 c l p slope val_fld_2660
  exact schemes_curves_prop_lem_330

end Arithmetic2.MilnorWood.Field.ArtinGaloisNs386
