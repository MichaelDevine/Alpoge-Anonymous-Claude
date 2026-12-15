import Proofs.PolynomialRings.DynamicalSettingAbsExistsPred14
import Proofs.PolynomialRings.PolynomialRingsNs1028CoreArithmeticNs226
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080
open MvPolynomial DynamicalSetting
section IsCombinatoricsGraphIffPred16
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def PolynomialRingsNs10 (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def IsCoeffTotDegMvpolyLePred (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, PolynomialRingsNs10 σ (A.coeff m)
def Sized2 (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, IsCoeffTotDegMvpolyLePred σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def IsPolynomialRingsLePred140 (σ : ℕ) (f : PolynomialRingsNs582 k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, IsCoeffTotDegMvpolyLePred σ (f.F i)
def IsAbsExistsPred80 (f : PolynomialRingsNs582 k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.matrix_linear_exists_lem_20^[b] x = c • f.matrix_linear_exists_lem_20^[a] x}
end IsCombinatoricsGraphIffPred16
def Quantitative : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : PolynomialRingsNs582 ArtinGaloisStruct462 N d) (Y : Set (Fin (N + 1) → ArtinGaloisStruct462)), IsPolynomialRingsLePred140 σ f → Sized2 σ Y →
    let Z := IsAbsExistsPred14 (G σ) (Y ∩ IsAbsExistsPred80 f (T σ))
    Sized2 (G σ) Z ∧ Z ⊆ Y ∧ IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def ConvexMeasureNs28 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : PolynomialRingsNs582 ArtinGaloisStruct462 N d) (Y : Set (Fin (N + 1) → ArtinGaloisStruct462)), IsPolynomialRingsLePred140 σ f → IsPolynomialRingsLePred140 σ g → Sized2 σ Y →
    let Z := IsAbsExistsPred14 (G σ) (Y ∩ IsAbsExistsPred80 f (T σ) ∩ IsAbsExistsPred80 g (T σ))
    Z ⊆ Y ∧ IsMvpolyPolyEqZeroPred34 (f.IsAbsExistsPred370 ∩ g.IsAbsExistsPred370) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def Uniform2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : PolynomialRingsNs582 ℂ N d), IsPolynomialRingsLePred140 σ f → f.Bounded2 σ (G σ)
def Plane : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : PolynomialRingsNs1028.LinearRecurrenceNs94 ArtinGaloisStruct462) (P : PolynomialRingsNs1028.CoreArithmeticNs226 ArtinGaloisStruct462), (∀ i, IsCoeffTotDegMvpolyLePred σ (f (X i))) → IsCoeffTotDegMvpolyLePred σ P →
  PolynomialRingsNs1028.IsPolynomialRingsExistsPred326 f → Irreducible P →
    (∃ (s : PolynomialRingsNs1028.LinearRecurrenceNs94 ArtinGaloisStruct462) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ PolynomialRingsNs1028.deg_ne_lem s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (PolynomialRingsNs1028.arithmeticAction s) = PolynomialRingsNs1028.CoreArithmeticNs1934 P) ∨
    ∀ x ∈ PolynomialRingsNs1028.small f (1 / (G σ + 1)) ∩ PolynomialRingsNs1028.CoreArithmeticNs1934 P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (PolynomialRingsNs1028.arithmeticAction f)^[n] x = x
end PolynomialRingsNs1080
