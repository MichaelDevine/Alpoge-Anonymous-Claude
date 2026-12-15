module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesSubmoduleRepIdeal
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraph596
public import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesInfPlaceGalois
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart3
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def IsPrimeSpectrumIdealPrimeMemPred (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def sumPrimeSpectrumDef (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j, φ x.2) / ((IsPrimeSpectrumIdealPrimeMemPred (L := L) v j).ncard : ℂ)

def idealNormIdealPrimeSpectrumDef (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  sumPrimeSpectrumDef φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def repSumDef (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, idealNormIdealPrimeSpectrumDef φ s vj

def zetaLseriesDef_10 {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def artinGaloisDef_436 : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def artinGaloisDef_1096 (h : artinGaloisDef_436 K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def artinGaloisDef_990 : artinGaloisDef_436 K L →* Gal(L/K) where
  toFun := artinGaloisDef_1096
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def galoisDef_6 (ψ : Gal(L/K) →* ℂˣ) : artinGaloisDef_436 K L →* ℂˣ :=
  ψ.comp artinGaloisDef_990

open scoped Classical in
def IsIdealGaloisMemPred [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : ZetaLSeriesNs6 K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def IsInfPlaceIffPred (ψ : Gal(L/K) →* ℂˣ) (c : ZetaLSeriesNs6 K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.inf_place_fld ↔ ψ τ ≠ 1)

def galoisDef_2 (φ : Gal(L/K) → ℂ) (h : artinGaloisDef_436 K L) : ℂ :=
  φ (artinGaloisDef_1096 h)

def sumGaloisDef [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, IsLogPrimeSumLePred (AnalyticZeroFree.idealDiscrPrimeDef L) σ s pj

end

end ArtinDedekindLSeries
