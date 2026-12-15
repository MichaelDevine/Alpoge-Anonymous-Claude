module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace WittSubspaceNs1076
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def polynomialRingsDef_230 (Φ : ω.SchemesCurvesNs168 o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem polynomial_rings_eq_lem_3390 (Φ : ω.SchemesCurvesNs168 o ξ) (g : K) : polynomialRingsDef_230 Φ [] g = g := rfl

theorem polynomial_rings_eq_lem_3002 (Φ : ω.SchemesCurvesNs168 o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    polynomialRingsDef_230 Φ (j :: w) g = Φ.D j (polynomialRingsDef_230 Φ w g) := rfl

def coreArithmeticDef_1896 {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end WittSubspaceNs1076
end Corollaries.LogCotangent
