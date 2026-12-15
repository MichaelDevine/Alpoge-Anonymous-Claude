import Proofs.PolynomialRings.PolynomialRingsMapsNsMapsCombinatoricsGraphNs4

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial DynamicalSetting PolynomialRingsMapsNs

section forms
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def Regular2 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular2 D m g ∧ ∀ i, Regular2 D m (g * z i)
end forms

section artin_galois_prop_lem_2850
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def CombinatoricsGraphNs772 (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev ArtinGaloisNs1088 (N d n : ℕ) (Ω : Type) : Type := MatrixLinearNs44 N d ⊕ Fin n × Fin (N + 1) → Ω
def ArtinGaloisNs1088.f (p : ArtinGaloisNs1088 N d n Ω) : MatrixLinearNs44 N d → Ω := fun i => p (.inl i)
def ArtinGaloisNs1088.γ (p : ArtinGaloisNs1088 N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def artin_galois_prop_lem_2850 (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (ArtinGaloisNs1088 N d n Ω) :=
  {p | p.f ∈ TensorLiouvilleTellNs N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, CombinatoricsGraphNs772 (p.γ v) (p.γ w) → v = w) ∧ ∀ v, CombinatoricsGraphNs772 (matrix_linear_exists_lem_20 p.f (p.γ v)) (p.γ (Φ v))}
def polynomial_rings_eq_lem_90 (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def MatrixLinearNs62 (A : Subgroup (Equiv.Perm (Fin n))) (p q : ArtinGaloisNs1088 N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, matrix_linear_exists_lem_20 q.f (g x) = g (matrix_linear_exists_lem_20 p.f x)) ∧ ∀ v, CombinatoricsGraphNs772 (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def absDef_170 (A : Subgroup (Equiv.Perm (Fin n))) (p : ArtinGaloisNs1088 N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | MatrixLinearNs62 A p (σ ∘ p)})
def ArtinGaloisNs1996 (Φ : Fin n → Fin n) (p : ArtinGaloisNs1088 N d n Ω) : Prop :=
  p ∈ artin_galois_prop_lem_2850 N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ artin_galois_prop_lem_2850 N d k Φ, eval q P = 0
def MatrixLinearNs104 (C μ : ℕ) (f : MatrixLinearNs44 N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ polynomial_rings_eq_lem_90 Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ artin_galois_prop_lem_2850 N d Ω Φ, p.f = f → ∀ K ≤ absDef_170 k A p, K.relfinrank (absDef_170 k A p) ∈ Set.Icc 1 μ → GeneralType k K
end artin_galois_prop_lem_2850

def CoreArithmeticNs186 (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def PolynomialRingsStruct : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (artin_galois_prop_lem_2850 N d k Φ).Nonempty → Irred (artin_galois_prop_lem_2850 N d k Φ) (artin_galois_prop_lem_2850 N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : ArtinGaloisNs1088 N d n Ω), ArtinGaloisNs1996 k Φ p ∧ AlgebraicIndependent k p.f
def IsCardExistsPred58 : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, CoreArithmeticNs186 fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : ArtinGaloisNs1088 N d n Ω),
  ArtinGaloisNs1996 k Φ p → GeneralType k (absDef_170 k ⊥ p) ∧ Algebra.trdeg k (absDef_170 k ⊥ p) + (N + 1) ^ 2 = Fintype.card (MatrixLinearNs44 N d)
def PolynomialRingsStruct278 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : ArtinGaloisNs1088 N d n Ω),
    ArtinGaloisNs1996 k Φ p ∧ (absDef_170 k (polynomial_rings_eq_lem_90 Φ) p).FG ∧ ¬ GeneralType k (absDef_170 k (polynomial_rings_eq_lem_90 Φ) p)
def Hyperbolic : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (MatrixLinearNs44 N d) ℤ), Ψ ≠ 0 ∧
  CoreArithmeticNs186 fun k Ω _ _ _ => ∀ f : MatrixLinearNs44 N d → Ω, aeval f Ψ ≠ 0 → MatrixLinearNs104 k C μ f
def IsPolynomialRingsExistsPred242 : Prop := ∀ d μ, 2 ≤ d → ∃ C, CoreArithmeticNs186 fun k Ω _ _ _ => ∀ f : MatrixLinearNs44 1 d → Ω, ¬ IsMvpolyPolyExistsPred4 f → MatrixLinearNs104 k C μ f
def CoreArithmeticNs12 : Prop := ∀ d μ, 2 ≤ d → ∃ C, CoreArithmeticNs186 fun k Ω _ _ _ => ∀ f : MatrixLinearNs44 1 d → Ω, MatrixLinearNs104 k C μ f
def IsPolyNatDegIffPred : Prop := CoreArithmeticNs186 fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (GeneralType k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def Quantitative : Prop := PolynomialRingsStruct ∧ IsCardExistsPred58 ∧ PolynomialRingsStruct278 ∧ Hyperbolic ∧ IsPolynomialRingsExistsPred242

end GT
