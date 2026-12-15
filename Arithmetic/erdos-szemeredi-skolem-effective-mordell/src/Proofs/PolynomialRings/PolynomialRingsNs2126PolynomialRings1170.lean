module
public import Proofs.ArtinGalois.CoreArithmeticNs2408MvpolyPolyDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def polynomialRingsDef_1170 (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def IsValAbsLePred2 (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (polynomialRingsDef_1170 w '' {x ∈ S | w x ≤ 1})

def PolynomialRingsNs648 : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def PolynomialRingsStruct330 : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; ArtinGaloisNs1820 (w.comap b) w t) ↔
    AlgebraicIndependent (IsValAbsLePred2 w (Set.range b)) (polynomialRingsDef_1170 w ∘ t))

def PolynomialRingsNs1914 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 Φ]
  (c : F →ₐ[ArtinGaloisStruct462] Φ) (s : ArtinGaloisDefsNs6) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), ArtinGaloisStruct134 s (mvpolyPolyDerivDef_50 w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (polynomialRingsDef_1170 w ∘ c ∘ T))) (polynomialRingsDef_1170 w (c f))

def IsValExistsPred8 : Prop := CoreArithmeticNs3038 → ArtinGaloisNs2006 → ∀ (Φ : Type) [Field Φ] [Algebra ArtinGaloisStruct462 Φ] (s : ArtinGaloisDefsNs6)
  (w : Valuation Φ ℝ≥0), IsArtinGaloisExistsPred20 s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[ArtinGaloisStruct462] Ω) (S : Ω), IsArtinGaloisExistsPred20 s w₀ ∧ mvpolyPolyDerivDef_50 w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ IsArtinGaloisEqPred516 l w₀ ![S]

def PolynomialRingsStruct368 : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
