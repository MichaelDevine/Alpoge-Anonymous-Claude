module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesSubmoduleRepIdeal
public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ArtinDedekindLSeries.ArtinGaloisNs2714

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def IsDiffLtPred (φ : (L ≃ₐ[K] L) → ℂ) (m : ℕ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s = Complex.exp (repSumDef φ s) * (s - 1) ^ m

abbrev RepStruct (G : Type) [Group G] : Type 1 :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V], Representation ℂ G V → ℕ

def IsRepEqPred {G : Type} [Group G] (N : RepStruct G) : Prop :=
  (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G V'), Nonempty (ρ.Equiv ρ') → N V ρ = N V' ρ') ∧
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
    N (V × W) (ρ.prod σ) = N V ρ + N W σ

def IsRepRepPropPred {G ι : Type} [Group G] {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) : Representation ℂ G (∀ i, E i) where
  toFun g := LinearMap.pi fun i => σ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp [Module.End.mul_apply]

end

end ArtinDedekindLSeries.ArtinGaloisNs2714
