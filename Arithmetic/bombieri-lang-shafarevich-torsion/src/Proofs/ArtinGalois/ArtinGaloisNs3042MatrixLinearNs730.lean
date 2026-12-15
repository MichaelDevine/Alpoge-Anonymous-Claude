import Proofs.PolynomialRings.MatrixLinearSysNsClosedPolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField MatrixLinearSysNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def MatrixLinearNs730 {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def abelianHeightsDef_160 (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def IsMvpolyPolyExistsPred82 (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, abelianHeightsDef_160 G ⊆ A →
  ∀ P ∈ J, MatrixLinearNs730 P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, MatrixLinearNs730 (a g) A) ∧ P = ∑ g ∈ G, a g * g
def IsArtinGaloisIffPred62 (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def Below (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (polynomial_rings_eq_lem_3886 k x) a → V.valuation a < 1 → O.valuation a < 1
def PolynomialRingsNs234 (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, IsMvpolyPolyCoeffLtPred6 V E fun a => aeval x (w a)
def SchemesCurvesNs922 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, PolynomialRingsNs234 E O V x m ∧ V.valuation (aeval x h) = 1
def CoreArithmeticNs1380 (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def tac_step_34 (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem artin_galois_iff_lem_194 {E : IntermediateField k Ω} {a : Ω} : a ∈ tac_step_34 E ↔ IsAlgebraic E a := by
  unfold tac_step_34; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure TensorLiouvilleNs46 (R : Type) [CommRing R] where
  φ : R →+* R
  I : Ideal R
  ε : ℕ → Ideal R → ℕ
  dim : Ideal R → ℕ
  B : ℕ
  N : ℕ
  maps : I ≤ I.comap φ
  zero : ∀ D : Ideal R, D.IsPrime → I ≤ D → ε 0 D = 1
  add : ∀ (a b : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε (a + b) D = ε a D * ε b ((Ideal.comap φ)^[a] D)
  pos : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → 0 < ε a D
  le : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D → ε a D ≤ B ^ a
  mono : ∀ (a : ℕ) (D D' : Ideal R), D.IsPrime → D'.IsPrime → I ≤ D → D ≤ D' → ε a D ≤ ε a D'
  val_lt_lem_294 : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  ideal_prime_le_fld : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  core_arithmetic_lt_lem_440 : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace ArtinGaloisNs1976
variable (S : ArtinGaloisNs1976 k)
def WittSubspaceNs1056 (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.GeneralPosition x → Algebra.IsAlgebraic (S.polynomialRingsDef_528 x) Ω
def core_arithmetic_eq_lem_236 (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def CoreArithmeticNs3006 : Set (Ideal S.R) := S.push '' {c | S.ArtinGaloisNs28 c ∧ S.CoreArithmeticPointsNs c}
def MatrixLinearNs60 (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.PolynomialRingsNs34 y fun b => σ ∘ y b}
def ArtinGaloisNs2456 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.MatrixLinearNs60 y)
def CoreArithmeticNs1748 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := tac_step_34 (S.ArtinGaloisNs2456 y)
structure PolynomialRingsNs852 (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : abelianHeightsDef_160 G ⊆ S.ArtinGaloisNs2456 y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.MatrixLinearNs60 y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : IsMvpolyPolyExistsPred82 G {P | MatrixLinearNs730 P (S.ArtinGaloisNs2456 y) ∧ eval (y 0) P = 0}
def MatrixLinearNs666 (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, IsMvpolyPolyPropPred34 O (y 0) D ∧ ∀ a ∈ S.CoreArithmeticNs1748 y, a ∈ O
def IsAbsExistsPred110 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | polyIdealPrimeDef E x' = polyIdealPrimeDef E x ∧ ∃ l, x' ∈ S.sum_ne_zero_of_abs_lem O l x}
end ArtinGaloisNs1976

end
end ArtinGaloisNs3042
