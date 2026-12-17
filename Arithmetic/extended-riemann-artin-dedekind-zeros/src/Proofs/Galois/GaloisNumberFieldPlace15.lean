import Mathlib
import Proofs.ZetaAndIdealCharacterConditions

namespace AuxNs288

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def numberFieldIdealDef {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def galoisNumberFieldIdealDef {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def aux_sym_851.auxDef_2049 {K : Type*} [Field K] [NumberField K] (c : aux_sym_851 K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.aux_sym_72 then s - 1 else 1) * c.complexCoeffDef s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def numberFieldDef_175 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : aux_sym_851 K), c.auxDef_2049

end

end Line

end AuxNs288
