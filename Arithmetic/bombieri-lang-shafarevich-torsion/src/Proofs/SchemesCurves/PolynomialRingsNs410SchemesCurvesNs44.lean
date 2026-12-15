import Proofs.SchemesCurves.PolynomialRingsNs410CoreArithmeticNs466
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesStruct78

namespace PolynomialRingsNs410

open CategoryTheory AlgebraicGeometry MvPolynomial ArtinGaloisNs790 SchemesCurvesNs36 Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure SchemesCurvesNs44 (k : AlgClosureLoc10) {G ι : Type} [MulAction (CoreArithmeticNs92 k) G] (x : G → ι → AlgebraicNumbers) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : AlgebraicNumbers), x a = c • x b → a = b
  smul : ∀ (g : CoreArithmeticNs92 k) a, ∃ c : AlgebraicNumbers, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → AlgebraicNumbers, y ≠ 0 → (∀ p : MvPolynomial ι AlgebraicNumbers,
    (∀ a (c : AlgebraicNumbers), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : AlgebraicNumbers), y = c • x a
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : ∀ p q : MvPolynomial ι AlgebraicNumbers, (∀ a (c : AlgebraicNumbers), eval (c • x a) (p * q) = 0) →
    (∀ a (c : AlgebraicNumbers), eval (c • x a) p = 0) ∨ ∀ a (c : AlgebraicNumbers), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure WittSubspaceNs24 (e : AlgebraicNumbers →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  core_arithmetic_eq_lem_19028 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  matrix_linear_exists_lem_198 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → AlgebraicNumbers), f z = c • fun i => e (y i)

def IsSchemesCurvesPropPred98 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure SchemesCurvesNs866 (e : AlgebraicNumbers →+* ℂ) {k : AlgClosureLoc10} (A : SchemesCurvesNs602 k) {ι : Type} (c : SchemesCurvesNs6 A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ ArtinGaloisNs1088 A (e.comp (algebraMap k AlgebraicNumbers))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.ArtinGaloisNs1958 (u z).artinGaloisDef_16 (f z)

end PolynomialRingsNs410
