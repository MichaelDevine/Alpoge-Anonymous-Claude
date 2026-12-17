import Proofs.Galois.GaloisIntermediateFieldValuation2
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleNeZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial IntermediateField aux_sym_10725
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def aux_sym_2554 {σ : Type} (P : MvPolynomial σ Ω) (A : Set Ω) : Prop := ∀ α, P.coeff α ∈ A
def aux_sym_1916 (G : Finset (MvPolynomial ι Ω)) : Set Ω := {a | ∃ g ∈ G, ∃ α, a = g.coeff α}
def auxDef_3593 (G : Finset (MvPolynomial ι Ω)) (J : Set (MvPolynomial ι Ω)) : Prop := ∀ A : Subring Ω, aux_sym_1916 G ⊆ A →
  ∀ P ∈ J, aux_sym_2554 P A → ∃ a : MvPolynomial ι Ω → MvPolynomial ι Ω, (∀ g, aux_sym_2554 (a g) A) ∧ P = ∑ g ∈ G, a g * g
def intermediateFieldAlgHomDef_9 (τ : Ω ≃ₐ[k] Ω) (E : IntermediateField k Ω) : Prop := ∀ a, τ a ∈ E ↔ a ∈ E
def AuxNs1162 (k : Type) [Field k] [Algebra k Ω] (x : ι → Ω) (V O : ValuationSubring Ω) : Prop :=
  ∀ a, IsIntegral (aux_sym_5923 k x) a → V.valuation a < 1 → O.valuation a < 1
def AuxNs789 (E : IntermediateField k Ω) (O V : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) : Prop :=
  (∀ a ∈ E, a ∈ V ↔ a ∈ O) ∧ (∀ j, x j ∈ V) ∧ ∃ w : Fin m → MvPolynomial ι k, intermediateFieldMvpolyCoeffDef V E fun a => aeval x (w a)
def aux_sym_10258 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : ι → Ω) (m : ℕ) (h : MvPolynomial ι k) : Prop :=
  ∃ V, AuxNs789 E O V x m ∧ V.valuation (aeval x h) = 1
def AuxNs2423 (E : IntermediateField k Ω) (a : Ω) : Prop := ∃ r : ℕ, a ^ ringExpChar k ^ r ∈ E
def aux_sym_9845 (E : IntermediateField k Ω) : IntermediateField k Ω := (algebraicClosure E Ω).restrictScalars k
theorem aux_iff_lem_589 {E : IntermediateField k Ω} {a : Ω} : a ∈ aux_sym_9845 E ↔ IsAlgebraic E a := by
  unfold aux_sym_9845; rw [mem_restrictScalars]; exact mem_algebraicClosure_iff

structure AuxNs1298 (R : Type) [CommRing R] where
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
  aux_sym_10587 : ∀ (a : ℕ) (D : Ideal R), D.IsPrime → I ≤ D →
    ∃ ρ ∉ D, ∀ D' : Ideal R, D'.IsPrime → D ≤ D' → ρ ∉ D' → ε a D' = ε a D
  dim_le : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim D ≤ N
  ideal_comap_fld : ∀ D : Ideal R, D.IsPrime → I ≤ D → dim (D.comap φ) = dim D
  aux_sym_5685 : ∀ D D' : Ideal R, D.IsPrime → D'.IsPrime → I ≤ D → D < D' → dim D' < dim D

namespace AuxStruct217
variable (S : AuxStruct217 k)
def aux_sym_9507 (Ω : Type) [Field Ω] [Algebra k Ω] : Prop := ∀ x : S.ι → Ω, S.AuxStruct27 x → Algebra.IsAlgebraic (S.aux_sym_4696 x) Ω
def aux_decl_367 (l : ℕ) (D : Ideal S.R) : ℕ := sInf {e | S.Loc l D e}
def aux_sym_8100 : Set (Ideal S.R) := S.push '' {c | S.AuxNs190 c ∧ S.AuxNs1192 c}
def AuxNs194 (y : ℤ → S.ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) := Subgroup.closure {σ | S.AuxNs124 y fun b => σ ∘ y b}
def AuxNs5395 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := fixedField (S.AuxNs194 y)
def aux_sym_4578 (y : ℤ → S.ι → Ω) : IntermediateField k Ω := aux_sym_9845 (S.AuxNs5395 y)
structure AuxNs2654 (y : ℤ → S.ι → Ω) (G : Finset (MvPolynomial S.ι Ω)) : Prop where
  mem : aux_sym_1916 G ⊆ S.AuxNs5395 y
  zero : ∀ g ∈ G, eval (y 0) g = 0
  fix : ∀ τ : Ω ≃ₐ[k] Ω, ∀ g ∈ G, (∀ σ ∈ S.AuxNs194 y, eval (σ ∘ y 0) (MvPolynomial.map (τ : Ω →+* Ω) g) = 0) →
    ∀ α, τ (g.coeff α) = g.coeff α
  div : auxDef_3593 G {P | aux_sym_2554 P (S.AuxNs5395 y) ∧ eval (y 0) P = 0}
def AuxNs1722 (y : ℤ → S.ι → Ω) (D : Ideal S.R) : Prop := ∃ O : ValuationSubring Ω, auxDef_1495 O (y 0) D ∧ ∀ a ∈ S.aux_sym_4578 y, a ∈ O
def intermediateFieldDef_20 (E : IntermediateField k Ω) (O : ValuationSubring Ω) (x : S.ι → Ω) : Set (S.ι → Ω) :=
  {x' | aux_sym_407 E x' = aux_sym_407 E x ∧ ∃ l, x' ∈ S.aux_sym_3679 O l x}
end AuxStruct217

end
end aux_sym_10583
