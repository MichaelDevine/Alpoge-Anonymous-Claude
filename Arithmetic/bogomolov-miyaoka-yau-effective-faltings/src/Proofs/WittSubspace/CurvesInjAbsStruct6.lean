import Proofs.WittSubspace.MilnorWoodCombinatoricsGraphEq
import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic2.MilnorWood.Curves
open MatrixLinearNs110

def InjAbsStruct6 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ combinatorics_graph_eq_lem_3162 α v) ∧ {v | combinatorics_graph_eq_lem_3162 α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * convex_measure_eq_lem_1400 α ≤ d * diffHeight α

def DiscrCoeffNatDegStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w}.Finite ∧ ∀ w, IsMvpolyPolyDiscrExistsPred4 m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def FinPlaceDiscrCoeffStruct : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → IsProdEqPred16 g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    combinatorics_graph_eq_lem_3162 β v = (v g.leadingCoeff)⁻¹

def FinPlaceFinrankLogStruct6 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ InjSurjStruct E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * primeSum S ≤ ∑ᶠ v, u v

def FinrankInjAbsStruct : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    primeSum {w | ¬ ArtinGaloisNs3078 f w} ≤ primeSum {w | ¬ IsMvpolyPolyDiscrExistsPred4 m f w} + convex_measure_eq_lem_1400 α / m / finrank F E

def IsWittSubspaceEqPred190 : Prop := DiscrNatDegProdStruct → DiscrCoeffNatDegStruct

def IsWittSubspaceEqPred1554 : Prop := DiscrNatDegProdStruct → FinPlaceDiscrCoeffStruct

def IsWittSubspaceEqPred1194 : Prop := DiscrNatDegProdStruct → FinPlaceInjStruct4 → InjAbsStruct2 → InjAbsStruct6 → DiscrCoeffNatDegStruct →
    FinPlaceDiscrCoeffStruct → FinPlaceFinrankLogStruct6 → FinrankInjAbsStruct

def IsWittSubspaceEqPred1290 : Prop := FinPlaceInjStruct4 → InjAbsStruct6 → FinrankInjAbsStruct → IsDiscrFinrankLogExistsPred → IsDiscrFinrankLogExistsPred16

def IsWittSubspaceEqPred72 : Prop := IsLogCoeffNatDegExistsPred → IsMvpolyPolyCoprimeExistsPred

structure WittSubspaceNs1034 : Prop where
  val_fld_2934 : InjAbsStruct6
  val_fld_744 : FinPlaceFinrankLogStruct6
  val_fld_3878 : IsWittSubspaceEqPred190
  val_fld_2154 : IsWittSubspaceEqPred1554
  val_fld_5142 : IsWittSubspaceEqPred1194
  val_fld_726 : IsWittSubspaceEqPred1290
  val_fld_4750 : IsWittSubspaceEqPred72

theorem WittSubspaceNs1034.top (s : WittSubspaceNs1034) (h₁ : DiscrNatDegProdStruct) (h₂ : FinPlaceInjStruct4) (h₃ : InjAbsStruct2) (h₄ : IsDiscrFinrankLogExistsPred) (h₅ : IsLogCoeffNatDegExistsPred) :
    IsDiscrFinrankLogExistsPred16 ∧ IsMvpolyPolyCoprimeExistsPred := by
  have val_fld_3878 := s.val_fld_3878 h₁
  have val_fld_2154 := s.val_fld_2154 h₁
  have val_fld_5142 := s.val_fld_5142 h₁ h₂ h₃ s.val_fld_2934 val_fld_3878 val_fld_2154 s.val_fld_744
  have val_fld_726 := s.val_fld_726 h₂ s.val_fld_2934 val_fld_5142 h₄
  have val_fld_4750 := s.val_fld_4750 h₅
  exact ⟨val_fld_726, val_fld_4750⟩

end Arithmetic2.MilnorWood.Curves
