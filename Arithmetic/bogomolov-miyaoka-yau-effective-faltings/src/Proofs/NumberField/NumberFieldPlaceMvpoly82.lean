import Proofs.NumberField.NumberFieldPlaceMatrixDefs3
import Proofs.NumberField.NumberFieldPlaceMvpoly102

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def aux_sym_4585 (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * aux_sym_5438 b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def numberFieldPlaceMvpolyDef_24 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), aux_sym_4585 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, AuxNs296 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → AuxNs38 w b u p
def AuxNs5302 : Prop := auxDef_10453 → numberFieldPlaceMvpolyDef_24

def mvpolyFinrankFinsetDef_3 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → aux_sym_7787, AuxNs395 F b → ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), aux_sym_4585 b u A Z ∧
      AuxNs6129 F b u (ε * (ht b + 1))
def AuxNs6327 : Prop := AuxNs1230 → AuxStruct11 → numberFieldPlaceMvpolyDef_24 → mvpolyFinrankFinsetDef_3

def mvpolyFinrankFinsetDef : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  numberFieldDef_25 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → aux_sym_7787, AuxNs395 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p.2 b u ∧ AuxNs6129 F b u (ε * (ht b + 1))
def auxDef_4358 : Prop := mvpolyFinrankFinsetDef_3 → AuxNs5088 → AuxNs985 → mvpolyFinrankFinsetDef

def auxDef_6516 : Prop := AuxNs1230 → mvpolyFinrankFinsetDef → aux_decl_748 → Core → AuxNs326 → numberFieldDef_202

end aux_sym_5167.AuxNs6225.AuxNs9
