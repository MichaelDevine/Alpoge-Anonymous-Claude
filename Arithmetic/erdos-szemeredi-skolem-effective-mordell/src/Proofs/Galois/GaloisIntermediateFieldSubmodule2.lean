import Mathlib

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open Function

abbrev AuxNs101 (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def aux_sym_353 (k : Type) [Field k] : AuxNs101 k := algebraMap (RatFunc k) (AuxNs101 k) RatFunc.X

variable {k : Type} [Field k]

abbrev aux_decl_438 (u : AuxNs101 k) : Subalgebra (Algebra.adjoin k {u}) (AuxNs101 k) :=
  integralClosure (Algebra.adjoin k {u}) (AuxNs101 k)

def aux_sym_4581 (s : Set (AuxNs101 k)) : Subgroup (AuxNs101 k ≃ₐ[k] AuxNs101 k) :=
  fixingSubgroup _ (insert (aux_sym_353 k) s ∪ {x | IsAlgebraic k x})

def AuxNs56 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def auxDef_173 {s : Set (AuxNs101 k)} {M : Type} [Group M] (χ : aux_sym_4581 s →* M) : Prop :=
  (∃ s' : Set (AuxNs101 k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (AuxNs101 k)), (∀ c, algebraMap k _ c ∈ O) → AuxNs56 O σ.1 id → χ σ = 1

def AuxNs1761 : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def AuxNs2185 : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def intermediateFieldAlgHomDef_4 : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def AuxNs446 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def idealDef_4 : Prop := ∀ (k : Type) [Field k] (u : AuxNs101 k) (P : Ideal (aux_decl_438 u)),
  u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹ → P.IsMaximal → (∀ x : aux_decl_438 u, ∃ c : aux_decl_438 u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (AuxNs101 k), (∀ x, x ∈ O ↔ ∃ a b : aux_decl_438 u, b ∉ P ∧ x * b = a) ∧
      ∀ x : aux_decl_438 u, x.1 ∈ O.nonunits ↔ x ∈ P

def AuxNs340 : Prop := ∀ (k : Type) [Field k] (y : AuxNs101 k), y ∈ aux_decl_438 (aux_sym_353 k) → y ∈ aux_decl_438 (aux_sym_353 k)⁻¹ →
  IsAlgebraic k y

def auxDef_9800 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (AuxNs101 k))
  (χ : aux_sym_4581 s →* Multiplicative (ZMod p)) (u : AuxNs101 k), u = aux_sym_353 k ∨ u = (aux_sym_353 k)⁻¹ → auxDef_173 χ →
    ∃ y ∈ aux_decl_438 u, ∀ σ : aux_sym_4581 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def submodulePrimeFinsetDef : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (AuxNs101 k)), s.Finite →
  ∃ v : Finset (AuxNs101 k), ∀ y ∈ aux_decl_438 (aux_sym_353 k), ∀ y' ∈ aux_decl_438 (aux_sym_353 k)⁻¹,
    (∀ σ ∈ aux_sym_4581 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ aux_decl_438 (aux_sym_353 k), ∃ a' ∈ aux_decl_438 (aux_sym_353 k)⁻¹,
      (∀ σ ∈ aux_sym_4581 s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (AuxNs101 k)) (v : Set (AuxNs101 k))

def primeDef_113 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (AuxNs101 k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : aux_sym_4581 s →* M), (∀ σ, χ σ ^ p = 1) → auxDef_173 χ →
    (Set.range χ).encard ≤ r

def algHomCardDef_5 : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (AuxNs101 k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → AuxNs101 k) (O : Fin N → ValuationSubring (AuxNs101 k))
    (φ : Fin N → AuxNs101 k ≃ₐ[k] AuxNs101 k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ aux_decl_438 (aux_sym_353 k), y ∈ O i) ∧ aux_sym_353 k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (aux_sym_353 k) s, φ i x = x) ∧
        AuxNs56 (O i) (φ i) (· ^ Fintype.card k ^ m)

def auxDef_2793 : Prop := AuxNs446 → idealDef_4 → auxDef_9800
def auxDef_12838 : Prop := AuxNs340 → auxDef_9800 → submodulePrimeFinsetDef → primeDef_113
def auxDef_2649 : Prop := AuxNs446 → idealDef_4 → algHomCardDef_5

end aux_sym_5167.aux_sym_6953.aux_sym_8254
