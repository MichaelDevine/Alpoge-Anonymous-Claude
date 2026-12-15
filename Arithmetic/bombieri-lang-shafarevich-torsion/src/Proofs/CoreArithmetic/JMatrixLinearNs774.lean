import Proofs.CoreArithmetic.SchemesCurvesNs286CoreArithmeticPred12
import Proofs.WittSubspace.TAbelianHeightsNs22
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs3620.J

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AlgClosureLoc10}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure MatrixLinearNs774 (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : MatrixLinearNs1282 Ω
  polynomial_rings_ne_zero_of_matrix_abs_lem : AbelianHeightsNs22 Λ
  le : K ≤ CoreArithmeticNs1946 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ CoreArithmeticNs1946 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  artin_galois_prop_lem_1672 : ∀ x, ∃ q : (Fin g → ℂ) → MatrixLinearNs1568 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω a b)) = c • q z

def CoreArithmeticNs1670 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → MatrixLinearNs1568 (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → convex_measure_exists_lem_240 Ω a' = z → ∃ c : ℂ, (fun b => σ (suppCoeffDef 4 Ω a b)) = c • q z

structure PolynomialRingsNs2238 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M) →* Module.End ℤ A) : Prop where
  sg : MatrixLinearNs1282 Ω
  ker : j.ker ≤ CoreArithmeticNs1946 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ CoreArithmeticNs1946 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset AlgebraicNumbers, ∀ σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  artin_galois_prop_lem_1672 : ∀ σ, CoreArithmeticNs1670 Ω j σ.1 (φ σ)

structure PolynomialRingsNs2010 {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers)
    (Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCoreArithmeticPropPred12 E θ g.1 N U ∧ ∀ a : PolynomialRingsStruct384 n, N • a ∈ MatrixLinearNs2444 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end CoreArithmeticNs3620.J
