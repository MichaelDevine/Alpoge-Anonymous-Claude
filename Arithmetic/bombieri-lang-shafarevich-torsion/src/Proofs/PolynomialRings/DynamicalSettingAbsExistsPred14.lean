import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def IsAbsExistsPred14 (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def CutOutInWeight (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := IsAbsExistsPred14 D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def IsPolynomialRingsExistsPred84 (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def PolynomialRingsNs582.Bounded2 (f : PolynomialRingsNs582 k N d) (D C : ℕ) : Prop := ∀ Y, CutOutInWeight D Y →
  IsMvpolyPolyEqZeroPred34 (f.IsAbsExistsPred370 ∩ Y) (IsAbsExistsPred14 C (f.IsAbsExistsPred370 ∩ Y)) ∧ ∀ n, IsPolynomialRingsExistsPred84 n (f.IsAbsExistsPred370 ∩ Y) → IsPolynomialRingsExistsPred84 C (f.IsAbsExistsPred370 ∩ Y)
def IsPolynomialRingsExistsPred132 : Prop := ∀ (N d D : ℕ) (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → ∃ C, f.Bounded2 D C
def IsCoeffExistsPred10 : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : PolynomialRingsNs582 ArtinGaloisStruct462 N d, (∀ i m, height_2 ![1, (f.F i).coeff m] ≤ H) →
  f.Bounded2 D C ∧ ∀ Y, CutOutInWeight D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, CutOutInWeight C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ IsMvpolyPolyEqZeroPred34 (f.small (C * η)) Z
end DynamicalSetting
