module
public import Proofs.CoreArithmetic.AbelianHeightsNs198CoreArithmeticEq
public import Proofs.ArtinGalois.ExplicitInequalitiesArtinGaloisLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height

def IsMvpolyPolyWeightedHomogExistsPred34 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def IsMvpolyPolyWeightedHomogExistsPred46 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def wittSubspaceDef_206 (m : ℕ) : ℕ := 151200 * m + 302399

def sumDef_434 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, 24 * E d (wittSubspaceDef_206 m)

def sumDef_122 (C : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  3 ^ (2 * (10 + ∑ d ∈ Finset.range 25, (C d (wittSubspaceDef_206 m) + d ^ 3 + d ^ 2)))

def wittSubspaceDef_474 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := sumDef_434 (fun d n => 4 * E 5 d n) m

def wittSubspaceDef_104 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := sumDef_122 (C 5) m

def wittSubspaceDef_486 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := wittSubspaceDef_474 E (2 * m + 1)

def wittSubspaceDef_262 (C : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := 923521 * wittSubspaceDef_104 C (2 * m + 1) ^ 2

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities
