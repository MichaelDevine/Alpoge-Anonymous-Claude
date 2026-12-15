import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon
import Proofs.WittSubspace.MilnorWoodPolarForm

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
open Genus (CoreArithmeticEchelonNs2 ConvexMeasureNs78)
open Genus.PolynomialRingsNs50 (ConvexMeasureNs20)
open WittSubspaceWeightsNs4 (CoreArithmeticEchelonNs MatrixLinearNs760 WittSubspaceNs1174 CoreArithmeticNs1096 IsHasSumCoeffNormLePred IsMatrixLinearExistsPred210 WittSubspaceNs360)

def WittSubspaceStruct270 : Prop := ∀ (E : Type) [Field E] (S : Subring E) (k : ℕ) (u : E⸨X⸩), CoreArithmeticEchelonNs2 k u → ConvexMeasureNs78 S u →
  ConvexMeasureNs78 S u⁻¹

def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), IsMarkedDisc g χ v ι μ →
  IsPolarForm m χ η → IsDisc g v ι μ ∧ ∃ (y : E⸨X⸩) (a : Fin n → E) (N : ℕ), CoreArithmeticEchelonNs2 (2 * g) y ∧
    ConvexMeasureNs78 {b | v b ≤ 1} y ∧ (∀ i, v (a i) ≤ 1) ∧ ∀ Ψ : F⸨X⸩ →+* E⸨X⸩, (∀ b : A, Ψ b.1 = ι b) →
      (∏ i, (y - algebraMap E _ (a i))) ^ N * Ψ η ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
        (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1))

def FinPlaceCoeffStruct : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g n m : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E)
  (η : F⸨X⸩), 0 < g → 0 < m → CoreArithmeticEchelonNs g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc g χ w.1 ι μ →
    IsPolarForm m χ η → IsIntegralForm m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def InfPlaceCoeffNormStruct : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → CoreArithmeticEchelonNs g A →
  IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ → IsPolarForm m χ η → HasUnitMass m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def FinrankStruct56 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g n : ℕ)
  (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F), CoreArithmeticEchelonNs g A → CoreArithmeticEchelonNs g (extend_2 A E) ∧
    ∃ χ' : Fin n → extend_2 A E →ₐ[E] E, SamePoints χ χ' ∧
      ∀ h : ℝ, MarkedHeightLe g χ h → MarkedHeightLe g χ' (finrank F E * h)

def FinrankStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n m : ℕ) (A : Subalgebra F F⸨X⸩)
  (χ : Fin n → A →ₐ[F] F) (h : ℝ), 0 < g → 0 < m → CoreArithmeticEchelonNs g A → MarkedHeightLe g χ h →
    PolarFormsLe m χ (m * (h + 4 * finrank ℚ F))

def IsWittSubspaceLtPred14 : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → MarkedHeightAt g n r ε B → FinPlaceDiscrFinrankStruct8 g n r ε (B + 4 * r)

def IsWittSubspaceEqPred626 : Prop := ∀ (g r : ℕ) (ε B : ℝ), FinPlaceDiscrFinrankStruct8 g 0 r ε B → FinPlaceDiscrFinrankStruct4 g r ε B

def IsWittSubspaceEqPred412 : Prop := MatrixLinearNs760 → WittSubspaceNs1174 → WittSubspaceStruct270 → IsMvpolyPolyLogHeightExistsPred → FinPlaceCoeffStruct

def IsWittSubspaceEqPred1212 : Prop := MatrixLinearNs760 → CoreArithmeticNs1096 → IsHasSumCoeffNormLePred → IsMatrixLinearExistsPred210 → IsMvpolyPolyLogHeightExistsPred → InfPlaceCoeffNormStruct

def IsWittSubspaceEqPred1468 : Prop := ConvexMeasureNs20 → WittSubspaceNs360 → FinrankStruct56

def IsWittSubspaceEqPred1336 : Prop := WittSubspaceNs360 → FinPlaceCoeffStruct → InfPlaceCoeffNormStruct → FinrankStruct4

def IsWittSubspaceEqPred84 : Prop := FinrankStruct56 → FinrankStruct4 → IsWittSubspaceLtPred14

structure WittSubspaceNs1034 : Prop where
  val_fld_6438 : WittSubspaceStruct270
  clear : IsMvpolyPolyLogHeightExistsPred
  val_fld_3754 : IsWittSubspaceEqPred412
  val_fld_3930 : IsWittSubspaceEqPred1212
  val_fld_158 : IsWittSubspaceEqPred1468
  val_fld_714 : IsWittSubspaceEqPred1336
  val_fld_624 : IsWittSubspaceEqPred84
  val_fld_4830 : IsWittSubspaceEqPred626

theorem WittSubspaceNs1034.top (h : WittSubspaceNs1034) (cells : ConvexMeasureNs20) (pull : MatrixLinearNs760) (val_fld_5642 : WittSubspaceNs1174) (convergent : CoreArithmeticNs1096)
    (val_fld_708 : IsHasSumCoeffNormLePred) (artin_galois_eq_lem_4804 : IsMatrixLinearExistsPred210) (card_le_lem_860 : WittSubspaceNs360) : IsWittSubspaceLtPred14 ∧ IsWittSubspaceEqPred626 := by
  have val_fld_6438 : WittSubspaceStruct270 := h.val_fld_6438
  have clear : IsMvpolyPolyLogHeightExistsPred := h.clear
  have val_fld_3754 : FinPlaceCoeffStruct := h.val_fld_3754 pull val_fld_5642 val_fld_6438 clear
  have val_fld_3930 : InfPlaceCoeffNormStruct := h.val_fld_3930 pull convergent val_fld_708 artin_galois_eq_lem_4804 clear
  have val_fld_158 : FinrankStruct56 := h.val_fld_158 cells card_le_lem_860
  have val_fld_714 : FinrankStruct4 := h.val_fld_714 card_le_lem_860 val_fld_3754 val_fld_3930
  have val_fld_624 : IsWittSubspaceLtPred14 := h.val_fld_624 val_fld_158 val_fld_714
  have val_fld_4830 : IsWittSubspaceEqPred626 := h.val_fld_4830
  exact ⟨val_fld_624, val_fld_4830⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.MatrixLinearDefsNs
