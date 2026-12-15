import Proofs.ArtinGalois.DynamicalSettingDynClosed2

set_option autoImplicit false
namespace DynamicalSetting
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def PolynomialRingsNs582.CoreArithmeticNs148 (f : PolynomialRingsNs582 k N d) : Prop := ∀ (j M : ℕ) (θ : PolynomialRingsNs582 k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → IsArtinGaloisNeZeroPred Γ →
  (∀ p ∈ Γ, Sum.elim (f.matrix_linear_exists_lem_20^[j] (p ∘ Sum.inl)) (θ.matrix_linear_exists_lem_20 (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def PolynomialRingsNs582.IsMvpolyPolyIrredExistsPred4 (f : PolynomialRingsNs582 k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def PolynomialRingsNs582.IsPolynomialRingsExistsPred300 (f : PolynomialRingsNs582 k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ SchemesCurvesPointsNs X ∧ dim X ≤ N ∧ f.matrix_linear_exists_lem_20^[b] '' X = X ∧ f.matrix_linear_exists_lem_20^[a] '' Y ⊆ X

def IsPolynomialRingsLePred82 : Prop := ∀ (N d : ℕ) (f : PolynomialRingsNs582 ℂ N d), 2 ≤ d → f.CoreArithmeticNs148 → f.IsMvpolyPolyIrredExistsPred4 → ∀ Y, SchemesCurvesPointsNs Y → dim Y ≤ N → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y → f.IsPolynomialRingsExistsPred300 Y

end DynamicalSetting
