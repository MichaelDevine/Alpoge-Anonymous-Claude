import Proofs.NumberField.NumberFieldPlaceLaurent5

noncomputable section

open NumberField Height Module MvPolynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962

def mvpolyDef_82 {R : Type} [CommRing R] (G : MvPolynomial (Fin 3) R) : Prop := ∀ (L : Type) [Field L] (ρ : R →+* L)
  (x : Fin 3 → L), G.eval₂ ρ x = 0 → (∀ i, (pderiv i G).eval₂ ρ x = 0) → x = 0

def numberFieldMvpolyFinrankDef_46 (δ r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (G : MvPolynomial (Fin 3) F) (x : Fin 3 → F), G.IsHomogeneous δ → mvpolyDef_82 G → eval x G = 0 →
    (δ - 3 : ℝ) * logHeight x ≤ (3 * (δ - 1) ^ 2 - 1 + ε) * logHeight (fun m : G.support => G.coeff m) +
      (1 + ε) * Real.log |(NumberField.discr F : ℝ)| + B

def auxDef_9408 : Prop := ∀ δ r : ℕ, 3 ≤ δ → ∀ ε > (0 : ℝ), ∃ B : ℝ, numberFieldMvpolyFinrankDef_46 δ r ε B

def auxDef_8414 : Prop := ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → numberFieldMvpolyFinrankDef_46 δ s (1 / (s + 1)) (ack 20 (s + 5))

def numberFieldDef_54 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → {w : FinitePlace F | ¬ AuxNs919 g A w.1}.Finite

end aux_sym_5167.aux_sym_7962
