import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13
import Proofs.Derivation.DerivationMvpolyMatrix46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662

noncomputable section

open MvPolynomial

abbrev mvpolyDef_295 (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) aux_sym_1422.aux_sym_4014

def AuxNs2107 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def idealComplexDef {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ AuxNs2107 p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def mvpolyIdealAlgHomDef_4 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → aux_sym_1422.aux_sym_4014, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap aux_sym_1422.aux_sym_4014 ℂ (Q v)}

def complexDef_34 {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def aux_sym_8126 {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def mvpolyIdealDef_13 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (mvpolyDef_295 n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def idealComplexDef_10 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), aux_sym_1422.complexDef_637 c → ∃ P ∈ mvpolyIdealAlgHomDef_4 p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ mvpolyIdealAlgHomDef_4 p, ¬ aux_sym_1422.complexDef_349 N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ mvpolyIdealAlgHomDef_4 p, aux_sym_8126 a P ≠ 1

def idealComplexDef_5 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ mvpolyIdealAlgHomDef_4 p, aux_sym_8126 a P = c

def idealComplexDef_11 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ AuxNs2107 p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    aux_sym_1422.auxDef_12854 (complexDef_34 P) i i' ∧ aux_sym_1422.auxDef_12854 (complexDef_34 P) i₂ i₂'}

def idealComplexDef_3 {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ idealComplexDef p ∧ (∃ i i' : Fin n, aux_sym_1422.auxDef_12854 (complexDef_34 P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ aux_sym_8126 a P = 1}

def linIndepIdealComplexDef {n k : ℕ} (p : Ideal (mvpolyDef_295 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ idealComplexDef p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    aux_sym_8126 a P = 1 ∧ aux_sym_8126 a' P = 1}

def aux_sym_10006 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → idealComplexDef_10 p → (idealComplexDef_11 p).Finite

def AuxNs2769 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → idealComplexDef_10 p → (idealComplexDef_3 p).Finite

def aux_sym_4202 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ mvpolyIdealAlgHomDef_4 p, aux_sym_8126 a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ idealComplexDef_5 p a) → (linIndepIdealComplexDef p).Finite

def idealDef_45 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ mvpolyIdealAlgHomDef_4 p, aux_sym_8126 a P ≠ 1) → (linIndepIdealComplexDef p).Finite

def idealDef_34 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n k : ℕ) (p : Ideal (mvpolyDef_295 n k)), mvpolyIdealDef_13 p → idealComplexDef_10 p → (linIndepIdealComplexDef p).Finite →
      (idealComplexDef_11 p ∪ idealComplexDef_3 p ∪ linIndepIdealComplexDef p).Finite

end

end aux_sym_2662
