import Proofs.NumberField.NumberFieldMatrixFinrank2
import Proofs.General.AuxModule23

namespace AuxNs4304

open AuxNs2092.K NumberField Height MvPolynomial Module

structure AuxNs6058 (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → aux_sym_6119 (Fin g) N → L
  aux_sym_5808 : aux_sym_4990 Ω
  aux_sym_8965 : ∀ j, AuxNs352 i (y j) (aux_sym_296 N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (aux_sym_296 N Ω (j • a)) Q = 0) →
    ∀ x, eval (aux_sym_296 N Ω x) Q = 0

def AuxNs6058.AuxNs6367 {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : AuxNs6058 g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def AuxNs1356 (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : AuxNs6058 g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.AuxNs6367 η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def AuxNs337 (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : AuxNs6058 g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.AuxNs6367 η → 1 + logHeight (o.y 0) ≤ c * η

def auxDef_5106 : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * aux_sym_5756 g ≤ N → 4 ∣ N →
  (AuxNs2565.AuxNs3104 → ∃ c, AuxNs337 g N d c fun _ => True) ∧
    (AuxNs2565.AuxNs417 → (∃ c, AuxNs1356 g N d c 1) ∧ ∀ D : ℕ, ∃ c, AuxNs337 g N d c (·.natAbs ≤ D))

end AuxNs4304
