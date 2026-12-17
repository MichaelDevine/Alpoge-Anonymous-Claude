module

public import Proofs.ArtinEulerFactorsAndContinuation
public import Proofs.Finrank.FinrankSubgroupComplex
public import Proofs.NumberField.NumberFieldPlaceIdeal15
public import Proofs.Galois.GaloisNumberFieldPlace34
public import Proofs.Calculus.PrimeComplexDeriv3
public import Proofs.Measure.MeasureIntegralGalois4
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace aux_sym_10207

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def idealAlgHomCardDef_3 (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def complexSumDef_3 (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ idealAlgHomCardDef_3 (L := L) v j, φ x.2) / ((idealAlgHomCardDef_3 (L := L) v j).ncard : ℂ)

def idealComplexDef_6 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  complexSumDef_3 φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def complexSumDef_24 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, idealComplexDef_6 φ s vj

def complexDef_448 {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def algHomSubgroupDef_2 : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def algHomDef_183 (h : algHomSubgroupDef_2 K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def auxDef_8459 : algHomSubgroupDef_2 K L →* Gal(L/K) where
  toFun := algHomDef_183
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def complexDef_590 (ψ : Gal(L/K) →* ℂˣ) : algHomSubgroupDef_2 K L →* ℂˣ :=
  ψ.comp auxDef_8459

open scoped Classical in
def galoisIdealComplexDef [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : aux_sym_851 K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def placeRingHomAlgHomDef (ψ : Gal(L/K) →* ℂˣ) (c : aux_sym_851 K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.aux_sym_4017 ↔ ψ τ ≠ 1)

def complexDef_201 (φ : Gal(L/K) → ℂ) (h : algHomSubgroupDef_2 K L) : ℂ :=
  φ (algHomDef_183 h)

def galoisComplexSumDef [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, primeComplexLogDef_2 (aux_sym_9833.idealAlgHomPrimeDef L) σ s pj

end

end aux_sym_10207
