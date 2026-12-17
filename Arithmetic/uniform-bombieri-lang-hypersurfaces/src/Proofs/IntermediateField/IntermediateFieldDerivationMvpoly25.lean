import Proofs.MvPolynomial.MvpolyMatrixDet45

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial AuxNs5946 aux_sym_8136

section aux_sym_4531
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def AuxNs315 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def auxDef_13048 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ AuxNs315 D m g ∧ ∀ i, AuxNs315 D m (g * z i)
end aux_sym_4531

section aux_sym_10093
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def aux_sym_7859 (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev aux_sym_3628 (N d n : ℕ) (Ω : Type) : Type := AuxNs165 N d ⊕ Fin n × Fin (N + 1) → Ω
def aux_sym_3628.f (p : aux_sym_3628 N d n Ω) : AuxNs165 N d → Ω := fun i => p (.inl i)
def aux_sym_3628.γ (p : aux_sym_3628 N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def aux_sym_10093 (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (aux_sym_3628 N d n Ω) :=
  {p | p.f ∈ aux_sym_340 N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, aux_sym_7859 (p.γ v) (p.γ w) → v = w) ∧ ∀ v, aux_sym_7859 (aux_sym_387 p.f (p.γ v)) (p.γ (Φ v))}
def aux_decl_416 (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def AuxNs199 (A : Subgroup (Equiv.Perm (Fin n))) (p q : aux_sym_3628 N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, aux_sym_387 q.f (g x) = g (aux_sym_387 p.f x)) ∧ ∀ v, aux_sym_7859 (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def aux_sym_3255 (A : Subgroup (Equiv.Perm (Fin n))) (p : aux_sym_3628 N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | AuxNs199 A p (σ ∘ p)})
def AuxNs4317 (Φ : Fin n → Fin n) (p : aux_sym_3628 N d n Ω) : Prop :=
  p ∈ aux_sym_10093 N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ aux_sym_10093 N d k Φ, eval q P = 0
def AuxNs327 (C μ : ℕ) (f : AuxNs165 N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ aux_decl_416 Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ aux_sym_10093 N d Ω Φ, p.f = f → ∀ K ≤ aux_sym_3255 k A p, K.relfinrank (aux_sym_3255 k A p) ∈ Set.Icc 1 μ → auxDef_13048 k K
end aux_sym_10093

def AuxNs366 (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def auxDef_14 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (aux_sym_10093 N d k Φ).Nonempty → auxDef_7465 (aux_sym_10093 N d k Φ) (aux_sym_10093 N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : aux_sym_3628 N d n Ω), AuxNs4317 k Φ p ∧ AlgebraicIndependent k p.f
def cardDef_53 : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, AuxNs366 fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : aux_sym_3628 N d n Ω),
  AuxNs4317 k Φ p → auxDef_13048 k (aux_sym_3255 k ⊥ p) ∧ Algebra.trdeg k (aux_sym_3255 k ⊥ p) + (N + 1) ^ 2 = Fintype.card (AuxNs165 N d)
def auxDef_8633 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : aux_sym_3628 N d n Ω),
    AuxNs4317 k Φ p ∧ (aux_sym_3255 k (aux_decl_416 Φ) p).FG ∧ ¬ auxDef_13048 k (aux_sym_3255 k (aux_decl_416 Φ) p)
def AuxNs5459 : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (AuxNs165 N d) ℤ), Ψ ≠ 0 ∧
  AuxNs366 fun k Ω _ _ _ => ∀ f : AuxNs165 N d → Ω, aeval f Ψ ≠ 0 → AuxNs327 k C μ f
def auxDef_7233 : Prop := ∀ d μ, 2 ≤ d → ∃ C, AuxNs366 fun k Ω _ _ _ => ∀ f : AuxNs165 1 d → Ω, ¬ mvpolyDef_7 f → AuxNs327 k C μ f
def AuxNs36 : Prop := ∀ d μ, 2 ≤ d → ∃ C, AuxNs366 fun k Ω _ _ _ => ∀ f : AuxNs165 1 d → Ω, AuxNs327 k C μ f
def auxDef_56 : Prop := AuxNs366 fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (auxDef_13048 k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def AuxNs305 : Prop := auxDef_14 ∧ cardDef_53 ∧ auxDef_8633 ∧ AuxNs5459 ∧ auxDef_7233

end GT
