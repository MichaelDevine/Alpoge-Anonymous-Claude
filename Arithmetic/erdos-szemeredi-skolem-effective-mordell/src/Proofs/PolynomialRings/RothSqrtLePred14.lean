module
public import Proofs.PolynomialRings.RothPrimeSpectrumIdeal

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def IsSqrtLePred14 (n d : ℕ) (κ : ℝ) : Prop := IsPolynomialRingsLePred90 n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def IsMvpolyPolyLePred92 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogCoprimeMvpolyNeZeroPred n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsMvpolyPolyLePred4 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsMvpolyPolyLePred20 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F → IsLogPrimeCoprimeNeZeroPred2 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def IsComputableExistsPred76 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred92 IsSqrtLePred14 fun n d t => C (n, d, t)

def IsComputableExistsPred32 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred4 IsSqrtLePred14 fun n d t => C (n, d, t)

def IsComputableExistsPred86 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ IsMvpolyPolyLePred20 IsSqrtLePred14 fun n d t => C (n, d, t)

def IsMvpolyPolyLePred90 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F →
    IsLogCoprimeMvpolyNeZeroPred (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

def IsMvpolyPolyIffPred6 (N C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ F : MvPolynomial (Fin 2) ℤ, WittSubspaceNs82 d F →
    IsLogPrimeCoprimeNeZeroPred (N d t) d 2 (1 / (2 * ((t : ℝ) + 1))) (C d t) F

theorem polynomial_rings_iff_lem_162 (C : ℕ → ℕ → ℕ → ℕ) : IsMvpolyPolyLePred22 C ↔ IsMvpolyPolyLePred92 IsMvpolyPolySqrtLePred C := Iff.rfl

theorem polynomial_rings_iff_lem_192 (C : ℕ → ℕ → ℕ → ℕ) : IsMvpolyPolyLePred14 C ↔ IsMvpolyPolyLePred4 IsMvpolyPolySqrtLePred C := Iff.rfl

theorem polynomial_rings_iff_lem_498 (C : ℕ → ℕ → ℕ → ℕ) : IsMvpolyPolyLePred8 C ↔ IsMvpolyPolyLePred20 IsMvpolyPolySqrtLePred C := Iff.rfl

theorem polynomial_rings_le_lem_58 :
    IsSqrtLePred14 40 3 (5 / 2) ∧ 2 * (1 / ((7 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) :=
  ⟨Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Arithmetic2.Roth
