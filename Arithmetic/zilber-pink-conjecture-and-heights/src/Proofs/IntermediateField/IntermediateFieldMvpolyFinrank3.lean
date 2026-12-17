import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786

open aux_sym_1422 aux_sym_2662 AuxNs1566 MvPolynomial

noncomputable section

variable {n : ℕ}

def complexDef_231 (K : Set ℂ) (δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  p = (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K}).radical

def mvpolyComplexDef_10 (K : Set ℂ) (e : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  ∀ S : Finset (Fin n), S.card = mvpolyIdealComplexDef_34 q + 1 →
    ∃ G ∈ q, G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def complexFinsetCardDef_8 (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, complexDef_349 N (x a) (x i)

def mvpolyIdealComplexDef_5 (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | complexFinsetCardDef_8 (mvpolyIdealComplexDef_50 q) r} : ℕ) : ℤ) - (mvpolyIdealComplexDef_34 q : ℤ)

def aux_sym_4123 (aux_sym_3724 : Ideal (MvPolynomial (Fin n) ℂ) → ℤ) (p q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ p ≤ q ∧ ∀ q', q'.IsPrime → p ≤ q' → q' < q → aux_sym_3724 q < aux_sym_3724 q'

def ex (n : ℕ) : ℕ := aux_sym_8248 3 (n + 8)

def auxDef_4500 : Prop :=
  ∀ (n δ : ℕ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), 2 ≤ δ → complexDef_231 Set.univ δ p → aux_sym_4123 mvpolyIdealComplexDef_5 p q →
    mvpolyComplexDef_10 Set.univ (δ ^ ex n) q ∧ ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyIdealComplexDef_50 q, ∃ y ∈ mvpolyIdealComplexDef_50 q, x i ≠ y i) →
      (∀ x ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (x i) (x k)) → N ≤ δ ^ ex n

def aux_sym_1797 (n δ A B D : ℕ) : ℕ := aux_sym_8248 ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 2 ^ 16)

def AuxNs1384 (K : Set ℂ) (ω : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  {q | aux_sym_4123 aux_sym_3781 p q}.Finite ∧ {q | aux_sym_4123 aux_sym_3781 p q}.ncard ≤ ω ∧ ∀ q, aux_sym_4123 aux_sym_3781 p q → mvpolyComplexDef_10 K ω q ∧
    (∀ i c, complexDef_637 c → (∀ x ∈ mvpolyIdealComplexDef_50 q, x i = c) → AuxNs5915 ω c) ∧
    ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ mvpolyIdealComplexDef_50 q, ¬ complexDef_637 (x i)) → (∀ x ∈ mvpolyIdealComplexDef_50 q, complexDef_349 N (x i) (x k)) → N ≤ ω

def intermediateFieldMvpolyFinrankDef_4 : Prop :=
  ∀ A B : ℕ, 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n δ D r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (aux_sym_1422.C.aux_sym_3604 t) ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)),
      AlgebraicIndependent ℚ t → FiniteDimensional (aux_sym_1422.C.aux_sym_3604 t) K₀ → Module.finrank (aux_sym_1422.C.aux_sym_3604 t) K₀ ≤ D →
      complexDef_231 K₀ δ p → AuxNs1384 K₀ (aux_sym_1797 n δ A B D) p

end

end AuxNs3786
