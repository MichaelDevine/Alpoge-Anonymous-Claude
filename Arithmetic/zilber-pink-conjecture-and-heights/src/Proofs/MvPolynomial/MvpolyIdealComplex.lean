import Mathlib
import Proofs.NumberField.NumberFieldMvpolyFinrank47

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs6287

noncomputable section

def aux_sym_1780 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def aux_sym_10172 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def mvpolyIdealComplexDef_60 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ aux_sym_1422.mvpolyIdealComplexDef_50 q ∧ ∀ j : Fin n, aux_sym_10172 P j ≠ 0}

def aux_sym_3781 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | aux_sym_2662.complexFinsetCardDef_6 (aux_sym_1780 '' mvpolyIdealComplexDef_60 a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (AuxNs4326.finrankSubmoduleComplexDef_5 (aux_sym_10172 '' mvpolyIdealComplexDef_60 a n q) : ℤ)) - (aux_sym_2662.mvpolyIdealComplexDef_34 q : ℤ)

def mvpolyIdealComplexDef_31 : Prop :=
  AuxNs4326.numberFieldFinrankSumDef → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ aux_sym_3781 a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → aux_sym_3781 a n q < e → ∃ q' ∈ Qs, q' ≤ q

def auxDef_11480 : Prop :=
  AuxNs4326.numberFieldFinrankSumDef → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → aux_sym_3781 a n q < aux_sym_3781 a n q'}.Finite

theorem aux_lem_7424 (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end AuxNs6287
