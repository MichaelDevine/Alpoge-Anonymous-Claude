import Mathlib

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open Function

abbrev ArtinGaloisNs8 (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def polynomialRingsDef_42 (k : Type) [Field k] : ArtinGaloisNs8 k := algebraMap (RatFunc k) (ArtinGaloisNs8 k) RatFunc.X

variable {k : Type} [Field k]

abbrev valPrimeDef (u : ArtinGaloisNs8 k) : Subalgebra (Algebra.adjoin k {u}) (ArtinGaloisNs8 k) :=
  integralClosure (Algebra.adjoin k {u}) (ArtinGaloisNs8 k)

def schemes_curves_eq_lem_1644 (s : Set (ArtinGaloisNs8 k)) : Subgroup (ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k) :=
  fixingSubgroup _ (insert (polynomialRingsDef_42 k) s ∪ {x | IsAlgebraic k x})

def CoreArithmeticNs22 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def IsDerivCoeffExistsPred {s : Set (ArtinGaloisNs8 k)} {M : Type} [Group M] (χ : schemes_curves_eq_lem_1644 s →* M) : Prop :=
  (∃ s' : Set (ArtinGaloisNs8 k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (ArtinGaloisNs8 k)), (∀ c, algebraMap k _ c ∈ O) → CoreArithmeticNs22 O σ.1 id → χ σ = 1

def SchemesCurvesNs250 : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def ArtinGaloisRingNs : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def InjStruct2 : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def CombinatoricsGraphNs38 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def IdealStruct4 : Prop := ∀ (k : Type) [Field k] (u : ArtinGaloisNs8 k) (P : Ideal (valPrimeDef u)),
  u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹ → P.IsMaximal → (∀ x : valPrimeDef u, ∃ c : valPrimeDef u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (ArtinGaloisNs8 k), (∀ x, x ∈ O ↔ ∃ a b : valPrimeDef u, b ∉ P ∧ x * b = a) ∧
      ∀ x : valPrimeDef u, x.1 ∈ O.nonunits ↔ x ∈ P

def WittSubspaceNs54 : Prop := ∀ (k : Type) [Field k] (y : ArtinGaloisNs8 k), y ∈ valPrimeDef (polynomialRingsDef_42 k) → y ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹ →
  IsAlgebraic k y

def SumStruct116 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ArtinGaloisNs8 k))
  (χ : schemes_curves_eq_lem_1644 s →* Multiplicative (ZMod p)) (u : ArtinGaloisNs8 k), u = polynomialRingsDef_42 k ∨ u = (polynomialRingsDef_42 k)⁻¹ → IsDerivCoeffExistsPred χ →
    ∃ y ∈ valPrimeDef u, ∀ σ : schemes_curves_eq_lem_1644 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def SubmodulePrimeStruct : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ArtinGaloisNs8 k)), s.Finite →
  ∃ v : Finset (ArtinGaloisNs8 k), ∀ y ∈ valPrimeDef (polynomialRingsDef_42 k), ∀ y' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹,
    (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ valPrimeDef (polynomialRingsDef_42 k), ∃ a' ∈ valPrimeDef (polynomialRingsDef_42 k)⁻¹,
      (∀ σ ∈ schemes_curves_eq_lem_1644 s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (ArtinGaloisNs8 k)) (v : Set (ArtinGaloisNs8 k))

def PrimeNcardStruct : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ArtinGaloisNs8 k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : schemes_curves_eq_lem_1644 s →* M), (∀ σ, χ σ ^ p = 1) → IsDerivCoeffExistsPred χ →
    (Set.range χ).encard ≤ r

def InjCardStruct6 : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (ArtinGaloisNs8 k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → ArtinGaloisNs8 k) (O : Fin N → ValuationSubring (ArtinGaloisNs8 k))
    (φ : Fin N → ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ valPrimeDef (polynomialRingsDef_42 k), y ∈ O i) ∧ polynomialRingsDef_42 k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (polynomialRingsDef_42 k) s, φ i x = x) ∧
        CoreArithmeticNs22 (O i) (φ i) (· ^ Fintype.card k ^ m)

def IsArtinGaloisEqPred432 : Prop := CombinatoricsGraphNs38 → IdealStruct4 → SumStruct116
def IsArtinGaloisEqPred2028 : Prop := WittSubspaceNs54 → SumStruct116 → SubmodulePrimeStruct → PrimeNcardStruct
def IsArtinGaloisEqPred410 : Prop := CombinatoricsGraphNs38 → IdealStruct4 → InjCardStruct6

end Arithmetic2.AbelianHeights.Semiabelian
