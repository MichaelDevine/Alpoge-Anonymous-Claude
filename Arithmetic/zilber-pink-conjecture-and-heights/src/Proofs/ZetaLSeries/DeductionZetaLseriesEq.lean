import Mathlib

namespace Deduction

open NumberField NumberField.InfinitePlace Complex

def IsZetaLseriesEqZeroPred : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

def Statement2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧
    ∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2

noncomputable def IsZetaLseriesLtPred (x : ℝ) : ℂ := if 0 < x then 1 else -1

structure ZetaLSeriesNs6 (K : Type*) [Field K] [NumberField K] where
  toFun : Ideal (𝓞 K) → ℂ
  modulus : Ideal (𝓞 K)
  inf_place_fld : Finset {v : InfinitePlace K // v.IsReal}
  val_fld_6644 : modulus ≠ ⊥
  map_top : toFun ⊤ = 1
  map_mul : ∀ I J : Ideal (𝓞 K), toFun (I * J) = toFun I * toFun J
  norm_le_one : ∀ I : Ideal (𝓞 K), ‖toFun I‖ ≤ 1
  eq_zero_iff : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (toFun I = 0 ↔ ¬ IsCoprime I modulus)
  map_span : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ modulus →
    toFun (Ideal.span {a}) = ∏ v ∈ inf_place_fld, IsZetaLseriesLtPred (embedding_of_isReal v.2 (a : K))

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

def IdealSuppSchemeStruct (c : ZetaLSeriesNs6 K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I = 1

noncomputable def coeff (c : ZetaLSeriesNs6 K) (n : ℕ) : ℂ :=
  ∑ᶠ (I : Ideal (𝓞 K)) (_ : Ideal.absNorm I = n), c.toFun I

noncomputable def lseriesCoeffDef (c : ZetaLSeriesNs6 K) (s : ℂ) : ℂ :=
  LSeries c.coeff s

noncomputable def cardDef_4 (c : ZetaLSeriesNs6 K) (s : ℂ) : ℂ :=
  Gammaℝ s ^ (nrRealPlaces K - c.inf_place_fld.card) * Gammaℝ (s + 1) ^ c.inf_place_fld.card *
    Gammaℂ s ^ nrComplexPlaces K

end ZetaLSeriesNs6

def DiffNormStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : ZetaLSeriesNs6 K),
    (∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.cardDef_4 s * c.lseriesCoeffDef s) ∧
      (¬ c.IdealSuppSchemeStruct → ξ 1 = 0 ∧ ξ 0 = 0)) ∧
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lseriesCoeffDef s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B)

def DedekindZetaDiscrDiffStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ ξ : ℂ → ℂ, Differentiable ℂ ξ ∧
    (∀ s : ℂ, ξ (1 - s) = ξ s) ∧
    ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s

def DiffExpNormStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : ZetaLSeriesNs6 K) (ξ : ℂ → ℂ), Differentiable ℂ ξ →
    (∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.cardDef_4 s * c.lseriesCoeffDef s) →
    ∃ C : ℝ, ∀ s : ℂ, ‖ξ s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))

open scoped Classical in
def InfPlaceGaloisIdealStruct : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ), ∃ c : ZetaLSeriesNs6 K,
    (∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
      c.toFun (Q.under (𝓞 K)) =
        if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0) ∧
    ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.inf_place_fld ↔ ψ τ ≠ 1)

structure MatrixLinearNs104 : Prop where
  card_abs_exists_lem_4 : IsZetaLseriesEqZeroPred
  val_fld_3698 : Statement2
  core_arithmetic_eq_lem_20824 : DedekindZetaDiscrDiffStruct
  matrix_linear_exists_of_coprime_lem_4 : DiffNormStruct
  order : DiffExpNormStruct
  val_fld_330 : InfPlaceGaloisIdealStruct

end Deduction
