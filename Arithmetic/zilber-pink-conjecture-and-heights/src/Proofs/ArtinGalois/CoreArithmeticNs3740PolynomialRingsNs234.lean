import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740
open MvPolynomial
open W hiding PolynomialRingsNs234 IsArtinGaloisMemPred48 IsMvpolyPolyIdealExistsPred158 IsExpExistsPred16
open MatrixLinearNs2372.F (AlgebraicNumbers)

section
variable {e : ℕ} (t : Fin e → ℂ)
def PolynomialRingsNs234 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgebraicNumbers) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def IsArtinGaloisMemPred48 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, PolynomialRingsNs234 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def IsExpExistsPred16 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgebraicNumbers k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, PolynomialRingsNs234 t O → a ∈ O) →
  ConvexMeasureNs2124 t 2 (Real.exp B) a → CombinatoricsGraphNs12 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def IsMvpolyPolyIdealExistsPred158 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → IsArtinGaloisMemPred48 t δ 1 (mvpolyPolyDef_32 t) ∧ ∀ (E : IntermediateField (mvpolyPolyDef_32 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (mvpolyPolyDef_32 t) E → FiniteDimensional E E' → IsArtinGaloisMemPred48 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → IsArtinGaloisMemPred48 t δ (ν * μ) E'.toSubfield

end PureShimura.CoreArithmeticNs3740
