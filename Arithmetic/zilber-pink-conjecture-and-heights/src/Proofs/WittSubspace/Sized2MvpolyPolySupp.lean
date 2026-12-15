module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceEq
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open AbcStatement Arithmetic2.PolynomialRingsNs518 IsDedekindDomain NumberField Real Module Height MvPolynomial

def IsMvpolyPolySuppLePred22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def IsMvpolyPolyWeightedHomogExistsPred14 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ Arithmetic2.V.EffectiveForm.Bounded2 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          (C m : ℝ) * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + 1 / ((m : ℝ) + 1))

def IsMvpolyPolyWeightedHomogExistsPred52 (E C : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ (G : MvPolynomial (Fin 3) ℤ) (w : ℕ), G ≠ 0 ∧ Arithmetic2.V.EffectiveForm.Bounded2 (E m) G ∧ w ≤ E m ∧
    G.IsWeightedHomogeneous ![2, 3, 4] w ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ (C m : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + 1 / ((m : ℝ) + 1))

def wittSubspaceDef_506 (g : ℕ) : ℕ := g * (g + 3)

def wittSubspaceDef_74 (g : ℕ) : ℕ := 108 * g + 3

def sumDef_194 (E : ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ d ∈ Finset.range 25, wittSubspaceDef_74 (E d (wittSubspaceDef_206 m))

def wittSubspaceDef_298 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ :=
  sumDef_194 (fun d n => wittSubspaceDef_506 (E 5 d n)) m

def wittSubspaceDef_130 (E : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ := wittSubspaceDef_298 E (2 * m + 1)

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
