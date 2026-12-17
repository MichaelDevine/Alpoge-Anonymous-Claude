import Proofs.NumberField.NumberFieldMatrixTrace
import Proofs.NumberField.NumberFieldMatrixDet10

namespace AuxNs4304

open Matrix SchemeGaloisNs NumberField

def numberFieldFinrankRingHomDef_20 (b n : ℕ) (P : ∀ {K : AuxStruct297} {A : AuxNs4256 K} {e g}, AuxNs4899 A e g → Prop) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (e : aux_sym_4014 →+* ℂ) (g : ℕ) (F : AuxNs4899 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) → P F

def AuxNs769 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := AuxNs2092.K.aux_sym_4990 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ auxDef_170 Ω) ∧ ∀ z ∈ auxDef_170 Ω, k • N *ᵥ z ∈ Λ

def matrixComplexComputableDef : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → AuxNs6634 Λ W → AuxNs5872 (matrixComplexDef_84 W) j →
  AuxNs4926 j (-J (Fin h) ℤ) t → AuxNs769 Λ Ω t.factorial → AuxNs5164 Ω W (H t).factorial

variable (β : ℕ → ℕ)

def AuxNs3176 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankRingHomDef (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    AuxNs6634 Λ Ω ∧ AuxNs3430 (H n) Ω ∧ AuxNs5872 (matrixComplexDef_84 Ω) j ∧ AuxNs4926 j (-J _ ℤ) (H n)

def computableDef_171 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, numberFieldFinrankRingHomDef (β n) n fun Λ =>
  ∀ Ω, AuxNs769 Λ Ω k.factorial → AuxNs3430 (H n k) Ω

def computableDef_148 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun F =>
  AuxNs1000 F.complex (H n).factorial ∧ ∃ E, AuxNs1974 F.complex E (H n).factorial

def computableDef_25 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun F =>
  ∀ χ, AuxNs947 χ → ∃ E, AuxNs1974 F.complex E (H n).factorial ∧ ∀ s, AuxNs3118 (F.law s) (χ s) E E

def matrixComputableFinsetDef : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (AuxNs257 g) (AuxNs257 g) ℝ × Matrix (AuxNs257 g) (AuxNs257 g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    numberFieldFinrankRingHomDef_20 (β n) n fun {_ _ _ g} F => ∀ E, AuxNs1974 F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ AuxNs246 F.complex x.1 a ∧ aᵀ * x.2 * a = E

def computableDef_187 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, AuxNs4185 g (min (β n) n) n (B n)

end AuxNs4304
