module

public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

namespace aux_sym_10207

open NumberField NumberField.InfinitePlace Complex

noncomputable def complexDef_348 (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure aux_sym_851 (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  aux_sym_4017 : Finset {v : InfinitePlace K // v.IsReal}
  aux_sym_10837 : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ aux_sym_4017, complexDef_348 (embedding_of_isReal v.2 (a : K))

namespace aux_sym_851

variable {K : Type*} [Field K] [NumberField K]

def aux_sym_72 (c : aux_sym_851 K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : aux_sym_851 K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def complexCoeffDef (c : aux_sym_851 K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def aux_sym_146 (c : aux_sym_851 K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.aux_sym_4017.card) * Gammaℝ (s + 1) ^ c.aux_sym_4017.card *
    Gammaℂ s ^ nrComplexPlaces K

end aux_sym_851

def numberFieldComplexDerivDef_4 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : aux_sym_851 K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.aux_sym_146 s * c.complexCoeffDef s) ∧
      (¬ c.aux_sym_72 → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.complexCoeffDef s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def numberFieldComplexDerivDef : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

end aux_sym_10207
