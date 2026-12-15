import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.PolynomialRings.ArtinGaloisNs78SubmoduleEq242

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open MvPolynomial PureShimura
variable {A κ : Type} [Fintype κ] (Y : Set A) (θ : A → κ → ℂ)
def PolynomialRingsNs96 (b : ℕ) (u : A → ℂ) : Set (κ ⊕ Unit → ℂ) := AbelianHeightsNs16.combinatoricsGraphDef_36 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) Y
def ConvexMeasureSitesNs2 (h : MvPolynomial κ ℂ) (b : ℕ) (u : A → ℂ) : Prop := CoreArithmeticNs2000 Y θ b u ∧ (vanishingIdeal ℂ (PolynomialRingsNs96 Y θ b u)).IsPrime ∧
  ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (PolynomialRingsNs96 Y θ b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ PolynomialRingsNs96 Y θ b u
variable {Y θ} {b d : ℕ} {u : A → ℂ}
omit [Fintype κ] in
theorem polynomial_rings_exists_lem_102 {z} : z ∈ PolynomialRingsNs96 Y θ b u ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ Y, z = Sum.elim (s • θ x) fun _ => s ^ b * u x := by
  simp [PolynomialRingsNs96, AbelianHeightsNs16.combinatoricsGraphDef_36, funext_iff]
def PolynomialRingsNs1500 : Prop := ∀ (A κ : Type) [Fintype κ] (Y : Set A) (θ : A → κ → ℂ) b (u : A → ℂ) h Δ p, PureShimuraBounds.B.TensorLiouvilleUltraNs Y θ Δ → p ∈ Y → eval (θ p) h ≠ 0 → θ p ≠ 0 → 0 < b →
  (∀ c, ConvexMeasureSitesNs2 Y θ h 1 (θ · c)) → (∀ L : MvPolynomial κ ℂ, L.IsHomogeneous b → ConvexMeasureSitesNs2 Y θ h b fun x => u x + eval (θ x) L) → u p ≠ 0 →
    ∃ P, CoreArithmeticNs1418.PolynomialRingsNs232 Set.univ (Δ * b) P ∧ eval (θ p) P ≠ 0 ∧ ∀ x ∈ Y, u x = 0 → eval (θ x) P = 0
end MixedShimuraBounds.ArtinGaloisNs78
