import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2
import Proofs.Matrix.MatrixComplexDeriv14

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}

def AuxNs420 (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤

structure AuxStruct67 (Λ : AddSubgroup (Fin g → ℂ))
    (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop) : Prop where
  ex : ∀ x, ∃ W q, x ∈ W ∧ R W q
  aux_sym_5811 : ∀ W q, R W q → IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0
  rel : ∀ W q W' q', R W q → R W' q' → ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c (W ∩ W') ∧
    ∀ z ∈ W ∩ W', q' z = c z • q z
  aux_sym_5201 : ∀ l ∈ Λ, ∀ W q, R W q → R ((· + l) ⁻¹' W) fun z => q (z + l)

def aux_sym_106 (H : Matrix (Fin g) (Fin g) ℂ) (z y : Fin g → ℂ) : ℂ := star y ⬝ᵥ H *ᵥ z

structure ComplexContinuousNormStruct (Λ : AddSubgroup (Fin g → ℂ)) (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop)
    (φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ) : Prop where
  cont : ∀ W q, R W q → ContinuousOn (φ W q) W
  rel : ∀ W q W' q', R W q → R W' q' → ∀ l ∈ Λ, ∀ z ∈ W, z + l ∈ W' →
    Real.exp (φ W q z) * ‖q' (z + l)‖ = Real.exp (φ W' q' (z + l)) * ‖q z‖

structure aux_sym_3548 (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ)
    (ϑ : (Fin g → ℂ) → I → ℂ) : Prop where
  aux_sym_8293 : H.IsHermitian
  diff : Differentiable ℂ ϑ
  aux_sym_5201 : ∀ l ∈ Λ, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z,
    ϑ (z + l) = (χ * Complex.exp (Real.pi * (aux_sym_106 H z l + aux_sym_106 H l l / 2))) • ϑ z

def aux_sym_5109 (g : ℕ) : AddSubgroup (V (Fin g)) := AddSubgroup.closure (Set.range aux_sym_5846)

def aux_sym_10920 (j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))) (σ : RingAut ℂ) (a a' : V (Fin g)) :
    Prop := AuxNs372.schemeRingHomDef_27 (σ : ℂ →+* ℂ) ≫ (j a).aux_decl_92 = (j a').aux_decl_92

structure MvpolyEvalProdStruct2 {k T J : Type} [Field k] [AddCommGroup T] (r : ℕ) (x : T → J → k) : Prop where
  ne : ∀ a, x a ≠ 0
  law : ∀ (i i' : J) (l : Fin (r - 2) → J), ∃ P : MvPolynomial (J ⊕ J) k,
    P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, r) ∧
      ∀ a b, MvPolynomial.eval (Sum.elim (x a) (x b)) P =
        x (a + b) i * x (a - b) i' * ∏ t, x b (l t)

end aux_sym_2950.T
