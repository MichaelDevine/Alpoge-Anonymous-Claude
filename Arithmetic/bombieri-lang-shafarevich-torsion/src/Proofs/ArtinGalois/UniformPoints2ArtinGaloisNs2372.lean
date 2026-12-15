import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.PolynomialRings.UniformPoints2CoreArithmeticEval
import Proofs.ConvexMeasure.ConvexMeasureNs1028CoreArithmeticNs1934

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT
open UniformBounds (IsMatrixLinearEqPred1128 ArtinGaloisStruct382)
open UniformBounds.GeneralPosition (CutOutInWeight points_2)
open SmoothHypersurfaces.EffectiveForm (LinearRecurrenceNatNs8)
def ArtinGaloisNs2372 (k : Type) [Field k] (σ C : ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w, Fintype.card ι + Fintype.card κ ≤ σ →
  (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → ConvexMeasureNs208.ConvexMeasureNs1028.AbelianHeightsNs314 C ((· ∘ π) '' ConvexMeasureNs208.ConvexMeasureNs1028.PolynomialRingsNs988 q w)
def IsArtinGaloisEqPred1510 : Prop := LinearRecurrenceNatNs8 (ArtinGaloisNs2372 ℂ)
def IsArtinGaloisEqPred2230 : Prop := LinearRecurrenceNatNs8 fun σ C => ArtinGaloisStruct382 fun k _ => ArtinGaloisNs2372 k σ C
def IsArtinGaloisEqPred1630 : Prop := IsArtinGaloisEqPred1510 → IsArtinGaloisEqPred2230
def IsConvexMeasureEqPred136 : Prop := IsArtinGaloisEqPred2230 → IsMatrixLinearEqPred1446
def IsComputableNcardExistsPred2 : Prop := ∀ μ : ℕ → ℕ, Computable μ → Uniformly fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ ∃ e ≤ B, σ ≤ e ∧ CutOutInWeight e Z ∧ ¬ Dominates (μ e) Z
def IsArtinGaloisEqPred862 : Prop := IsMatrixLinearEqPred1446 → Uniform2 → IsComputableNcardExistsPred2
def IsCardEqPred4 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ _ D => UniformBounds.CoreArithmeticNs184 k K → ∀ m > 0, UniformBounds.ConvexMeasureSitesNs k K m → ∀ w ≥ (Fintype.card σ + 2) * (m + 1) ^ 2, UniformBounds.IsSubmoduleAbsExistsPred18 k (UniformBounds.CombinatoricsGraphNs470 D w : Set K)
def IsArtinGaloisLePred18 : Prop := LinearRecurrenceNatNs8 fun σ C => ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), CutOutInWeight σ X → CoreArithmeticEvalNs σ X → Dominates C X
def IsArtinGaloisEqPred1722 : Prop := IsArtinGaloisLePred18 → Uniform2 → IsComputableNcardExistsPred2 → IsPolynomialRingsEqPred2 ∧ PolynomialRingsNs12
def IsArtinGaloisEqPred1694 : Prop := UniformBounds.GeneralPosition.Bounded2 → WittSubspaceNs138
def IsArtinGaloisEqPred2012 : Prop := Uniform2 → IsMvpolyPolyFinrankEventuallyPred
theorem combinatorics_graph_prop_of_finrank_mono_lem (u : Uniform2) (cmp : IsMatrixLinearEqPred1446) (core_arithmetic_iff_lem_956 : IsArtinGaloisEqPred862) (bne : IsArtinGaloisLePred18) (artin_galois_eq_lem_7742 : IsArtinGaloisEqPred1722) (matrix_linear_exists_lem_854 : IsArtinGaloisEqPred1694) (b : UniformBounds.GeneralPosition.Bounded2) (polynomial_rings_eq_lem_5384 : IsArtinGaloisEqPred2012) : IsPolynomialRingsEqPred982 :=
  have l := artin_galois_eq_lem_7742 bne u (core_arithmetic_iff_lem_956 cmp u)
  ⟨l.1, l.2, matrix_linear_exists_lem_854 b, polynomial_rings_eq_lem_5384 u⟩
end UniformPoints2
