import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
noncomputable section
namespace DynamicalSetting
open MvPolynomial
variable {N d : ℕ}

def PolynomialRingsNs582.CoreArithmeticNs228 (f : PolynomialRingsNs582 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.matrix_linear_exists_lem_20^[b] '' Y = f.matrix_linear_exists_lem_20^[a] '' Y
def tangent_2 (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def PolynomialRingsNs582.IsDerivBijAbsExistsPred (f : PolynomialRingsNs582 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.matrix_linear_exists_lem_20^[b] x = c • f.matrix_linear_exists_lem_20^[a] x) ∧ Function.Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[b] x) ∧
    fderiv ℂ f.matrix_linear_exists_lem_20^[b] x '' tangent_2 Y x = fderiv ℂ f.matrix_linear_exists_lem_20^[a] x '' tangent_2 Y x}
def IsDerivBijIffPred : Prop := ∀ (N d : ℕ) (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → ∀ Y, SchemesCurvesPointsNs Y →
  (IsMvpolyPolyEqZeroPred34 (f.IsDerivBijAbsExistsPred Y) Y ↔ f.CoreArithmeticNs228 Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.matrix_linear_exists_lem_20^[n] x))
def PolynomialRingsNs582.IsPolynomialRingsExistsPred42 (f : PolynomialRingsNs582 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : PolynomialRingsNs582 ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : Homogeneous2 θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ IsArtinGaloisNeZeroPred Γ ∧ (∀ p ∈ Γ, Sum.elim (f.matrix_linear_exists_lem_20^[j] (p ∘ Sum.inl)) (θ.matrix_linear_exists_lem_20 (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.matrix_linear_exists_lem_20^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def TensorLiouvilleLocalNs : Prop := ∀ (N d : ℕ) (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → ∀ Y, SchemesCurvesPointsNs Y → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y → f.CoreArithmeticNs228 Y ∨ f.IsPolynomialRingsExistsPred42 Y

end DynamicalSetting
