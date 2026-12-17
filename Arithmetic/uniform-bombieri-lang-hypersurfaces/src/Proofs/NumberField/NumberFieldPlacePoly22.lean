import Proofs.NumberField.NumberFieldPlaceMvpoly101
import Proofs.Galois.GaloisIntermediateFieldNumberField19

noncomputable section

open NumberField Height Module Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs6255
open aux_sym_279

def numberFieldDef_198 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (α : Fin d → E), 3 ≤ d → Function.Injective α →
  (∀ v, 1 ≤ aux_sym_5851 α v) ∧ {v | aux_sym_5851 α v ≠ 1}.Finite ∧ (d - 2 : ℝ) * aux_sym_2126 α ≤ d * diffHeight_2 α

def numberFieldPolyCoeffDef_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (f : F[X]), f.Monic → m ∣ f.natDegree →
  f.discr ≠ 0 → {w | ¬ placeMvpolyPolyDef m f w}.Finite ∧ ∀ w, placeMvpolyPolyDef m f w → ∃ (a b t : F) (g : F[X]), a ≠ 0 ∧ t ≠ 0 ∧
    g = C (t ^ m / a ^ f.natDegree) * f.comp (C a * X + C b) ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

def numberFieldPlacePolyDef_3 : Prop := ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (g : E[X]) (β : Fin d → E)
  (v : FinitePlace E), 3 ≤ d → g ≠ 0 → polyProdDef_14 g β → (∀ i, v (g.coeff i) ≤ 1) → v g.discr = 1 →
    aux_sym_5851 β v = (v g.leadingCoeff)⁻¹

def numberFieldPlaceFinrankDef_71 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (S : Set (FinitePlace F)) (u : FinitePlace E → ℝ), S.Finite → (∀ v, 0 ≤ u v) → (Function.support u).Finite →
  (∀ w ∈ S, ∃ t : F, t ≠ 0 ∧ w t < 1 ∧ ∀ v ∈ aux_sym_325 E {w}, -Real.log (v (algebraMap F E t)) ≤ u v) →
    finrank F E * primeSum_2 S ≤ ∑ᶠ v, u v

def numberFieldPolyFinrankDef_13 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d m : ℕ)
  (f : F[X]) (α : Fin d → E), 3 ≤ d → m ∣ d → Function.Injective α → f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
    primeSum_2 {w | ¬ AuxNs6688 f w} ≤ primeSum_2 {w | ¬ placeMvpolyPolyDef m f w} + aux_sym_2126 α / m / finrank F E

def auxDef_1805 : Prop := polyAlgHomFinsetDef → numberFieldPolyCoeffDef_5

def auxDef_13785 : Prop := polyAlgHomFinsetDef → numberFieldPlacePolyDef_3

def auxDef_10518 : Prop := polyAlgHomFinsetDef → numberFieldPlaceAlgHomDef_4 → numberFieldPolyAlgHomDef_5 → numberFieldDef_198 → numberFieldPolyCoeffDef_5 →
    numberFieldPlacePolyDef_3 → numberFieldPlaceFinrankDef_71 → numberFieldPolyFinrankDef_13

def auxDef_11530 : Prop := numberFieldPlaceAlgHomDef_4 → numberFieldDef_198 → numberFieldPolyFinrankDef_13 → numberFieldPolyFinrankDef → numberFieldLogDef_17

def auxDef_863 : Prop := coeffDef_37 → mvpolyCoeffEvalDef

structure AuxNs5867 : Prop where
  fld_1313 : numberFieldDef_198
  fld_346 : numberFieldPlaceFinrankDef_71
  aux_sym_6472 : auxDef_1805
  aux_sym_3678 : auxDef_13785
  aux_sym_8419 : auxDef_10518
  aux_sym_1512 : auxDef_11530
  aux_sym_7838 : auxDef_863

theorem AuxNs5867.top (s : AuxNs5867) (h₁ : polyAlgHomFinsetDef) (h₂ : numberFieldPlaceAlgHomDef_4) (h₃ : numberFieldPolyAlgHomDef_5) (h₄ : numberFieldPolyFinrankDef) (h₅ : coeffDef_37) :
    numberFieldLogDef_17 ∧ mvpolyCoeffEvalDef := by
  have aux_sym_6472 := s.aux_sym_6472 h₁
  have aux_sym_3678 := s.aux_sym_3678 h₁
  have aux_sym_8419 := s.aux_sym_8419 h₁ h₂ h₃ s.fld_1313 aux_sym_6472 aux_sym_3678 s.fld_346
  have aux_sym_1512 := s.aux_sym_1512 h₂ s.fld_1313 aux_sym_8419 h₄
  have aux_sym_7838 := s.aux_sym_7838 h₅
  exact ⟨aux_sym_1512, aux_sym_7838⟩

end aux_sym_5167.aux_sym_7962.AuxNs6255
