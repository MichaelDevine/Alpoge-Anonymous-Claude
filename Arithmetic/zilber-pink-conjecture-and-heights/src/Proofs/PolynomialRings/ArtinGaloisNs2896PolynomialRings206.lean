import Mathlib
import Proofs.AbelianHeights.PolynomialRingsNs1492PrimeSpectrumIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2896

noncomputable section

def polynomialRingsDef_206 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def mvpolyPolyIdealDef_200 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def IsMvpolyPolyIdealNeZeroPred16 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ PolynomialRingsNs360.mvpolyPolyDef_1024 q ∧ ∀ j : Fin n, mvpolyPolyIdealDef_200 P j ≠ 0}

def defect (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | TensorLiouvilleNs66.IsMvpolyPolyIdealExistsPred108 (polynomialRingsDef_206 '' IsMvpolyPolyIdealNeZeroPred16 a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (PolynomialRingsNs1492.mvpolyPolyIdealDef_108 (mvpolyPolyIdealDef_200 '' IsMvpolyPolyIdealNeZeroPred16 a n q) : ℤ)) - (TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q : ℤ)

def IsMvpolyPolyIdealExistsPred86 : Prop :=
  PolynomialRingsNs1492.IsFinrankSumExistsPred2 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ defect a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → defect a n q < e → ∃ q' ∈ Qs, q' ≤ q

def IsMvpolyPolyIdealLePred22 : Prop :=
  PolynomialRingsNs1492.IsFinrankSumExistsPred2 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → defect a n q < defect a n q'}.Finite

theorem mvpoly_poly_ideal_eq_lem_32 (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end ArtinGaloisNs2896
