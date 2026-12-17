import Proofs.Scheme.SchemeNumberFieldPlace8
import Proofs.Scheme.SchemeIntermediateFieldNumberField15

noncomputable section

namespace aux_sym_5167.AuxNs6225

open AuxNs2369 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def schemeDef_68 : Prop := ∃ (C : AuxNs2369 ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.aux_sym_2928 ∧ schemeLocalRingDef C O 1 t i ∧ ¬schemeLocalRingDef C O 0 t i

namespace AuxNs112

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure DerivationPolyAlgHomStruct (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  aux_sym_4111 : IsFractionRing (aux_sym_354 O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] aux_sym_354 O ψ)
  aux_sym_1508 : ∃ δ : Derivation O (aux_sym_354 O ψ) (aux_sym_354 O ψ), δ ≠ 0 ∧ IsDualising2 δ ∧ auxDef_4549 δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : aux_sym_354 O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def polyAevalDef_9 (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def polyAevalDef_20 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → polyAevalDef_9 x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ aux_sym_354 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def polyIdealCoeffDef_2 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → polyAevalDef_9 x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → DerivationPolyAlgHomStruct O x a

def auxDef_2319 : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), polyAevalDef_9 x y a ∧ polyAevalDef_9 x⁻¹ (y / x ^ 4) a.reverse ∧ auxDef_3164 ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ aux_decl_512 ℚ K

def aux_sym_4461 : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def auxDef_12058 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising2 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def AuxStruct203 : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → IsDualising2 δ → auxDef_4549 δ →
    ∃ θ, IsNodalChart2 t j.opensRange θ

def schemePolyAlgHomDef : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), auxDef_3164 F K → Transcendental F x → DerivationPolyAlgHomStruct O x a → DerivationPolyAlgHomStruct O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : AuxNs2369 F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, schemeLocalRingDef C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def auxDef_7115 : Prop := polyAevalDef_20
def auxDef_11441 : Prop := AuxNs409.derivationAevalDef_3 → polyAevalDef_20 → polyIdealCoeffDef_2
def auxDef_4311 : Prop := AuxStruct230 → auxDef_2319
def auxDef_10395 : Prop := aux_sym_4461
def auxDef_6508 : Prop := AuxNs409.AuxNs257 → AuxNs409.AuxNs1834 → AuxNs409.idealLocalizationDef → auxDef_12058
def AuxNs1326 : Prop := AuxNs409.AuxNs1834 → AuxStruct203
def auxDef_6360 : Prop := AuxStruct230 → auxDef_12058 → AuxStruct203 → schemePolyAlgHomDef
def auxDef_9434 : Prop := AuxStruct230 → polyIdealCoeffDef_2 → auxDef_2319 → aux_sym_4461 → schemePolyAlgHomDef → schemeDef_68

end AuxNs112

end aux_sym_5167.AuxNs6225
