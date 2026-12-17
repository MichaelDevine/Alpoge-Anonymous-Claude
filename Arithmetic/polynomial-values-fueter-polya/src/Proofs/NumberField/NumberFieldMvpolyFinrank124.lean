module
public import Proofs.NumberField.NumberFieldFinrankLog11
public import Proofs.NumberField.NumberFieldDerivationMvpoly55
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def mvpolyIdealEventuallyDef : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def AuxNs2983 : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (auxDef_7524 (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (aux_sym_9001 ρ x) q ≠ 0

def auxDef_7521 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), AuxNs5459 N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), prodDef_77 ρ x₀ ≠ 0 →
        (∀ i, prodDef_77 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + sumDef_41 ρ + e)) →
        ∑ i, auxDef_13439 ρ (x i) ≤ sumDef_93 (auxDef_7956 ρ ∪ ⋃ i, auxDef_8720 ρ (x i)) +
          ε * logHeight (aux_sym_9001 ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def AuxNs4835 : Prop :=
  numberFieldFinrankLogDef_38 → numberFieldFinrankLogDef_120 → numberFieldFinrankDef_2 → aux_sym_5167.V.aux_sym_388.numberFieldSumDef_8 →
    aux_sym_5167.AuxNs1866.numberFieldDef_177 → auxDef_7521

def auxDef_7809 : Prop :=
  numberFieldMvpolyFinrankDef_122 → mvpolyIdealEventuallyDef → AuxNs2983 → auxDef_7521 → aux_sym_5167.AuxNs1607.numberFieldDef_3 →
    ∀ (N k e : ℕ) (κ : ℝ), AuxNs5459 N (k + 2) → auxDef_5947 N k e κ

end aux_sym_5167.AuxNs4620
