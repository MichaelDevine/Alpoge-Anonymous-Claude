import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Proofs.Scheme.SchemeNumberFieldRingHom5

namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev auxDef_5114 (n : Type) : Type := (n → ℝ) × (n → ℝ)

def AuxNs628 (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def complexExpDef_7 (t : ℂ) : ℂ := exp (Real.pi * I * t)

def complexDef_592 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def matrixComplexDef_131 (Ω : Matrix n n ℂ) (a : auxDef_5114 n) : n → ℂ :=
  Ω *ᵥ complexDef_592 a.1 + complexDef_592 a.2

def auxDef_850 (a b : auxDef_5114 n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def aux_sym_1429 (l : (n → ℤ) × (n → ℤ)) : auxDef_5114 n := (fun i => l.1 i, fun i => l.2 i)

def auxDef_3480 (a : auxDef_5114 n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = aux_sym_1429 l

def AuxNs4011 (Ω : Matrix n n ℂ) (k : ℝ) (F : auxDef_5114 n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = complexExpDef_7 (k * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)) * f (matrixComplexDef_131 Ω a)

noncomputable def aux_decl_655 (k : ℝ) (b : auxDef_5114 n) (F : auxDef_5114 n →
    ℂ) (a : auxDef_5114 n) : ℂ := complexExpDef_7 (k * auxDef_850 b a) * F (a + b)

noncomputable def matrixComplexSumDef_18 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, complexExpDef_7 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def matrixComplexDef_110 (Ω : Matrix n n ℂ) (a : auxDef_5114 n) : ℂ :=
  complexExpDef_7 (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a) * matrixComplexSumDef_18 Ω (matrixComplexDef_131 Ω a)

noncomputable def auxDef_9866 {m : ℕ} (b : auxDef_246 n m) : auxDef_5114 n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def auxDef_6720 (m : ℕ) (Ω : Matrix n n ℂ) (a : auxDef_5114 n)
    (b : auxDef_246 n m) : ℂ :=
  aux_decl_655 1 (auxDef_9866 b) (matrixComplexDef_110 Ω) ((m : ℝ) • a)

noncomputable def matrixComplexDef_132 (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : auxDef_246 n m) : ℂ :=
  complexExpDef_7 (complexDef_592 (auxDef_9866 b).1 ⬝ᵥ (matrixComplexDef_131 Ω (auxDef_9866 b) +
    (2 * m : ℂ) • z)) * matrixComplexSumDef_18 Ω ((m : ℂ) • z + matrixComplexDef_131 Ω (auxDef_9866 b))

end aux_sym_4781.AuxNs5210

namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev auxDef_12653 (n : Type) : Type := (n → ℚ) × (n → ℚ)

def auxDef_2073 (a b : auxDef_12653 n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def auxDef_6338 (n : Type) : AddSubgroup (auxDef_12653 n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def auxDef_8180 {m : ℕ} (b : auxDef_246 n m) : auxDef_12653 n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def aux_sym_10426 (a : auxDef_12653 n) : auxDef_5114 n := (fun i => a.1 i, fun i => a.2 i)

structure AuxNs2352 (r : ℕ) (e : ℚ → k) (θ : auxDef_12653 n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  aux_sym_5201 : ∀ a, ∀ l ∈ auxDef_6338 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + auxDef_2073 a l) * θ a
  aux_sym_9317 : ∃ c : auxDef_246 n r → ℚ, ∀ a : Fin (2 * r) → auxDef_12653 n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + auxDef_2073 (auxDef_8180 b) (∑ j, a j)) * ∏ i,
        θ (a i + auxDef_8180 b)

def auxDef_5806 (r : ℕ) (θ : auxDef_12653 n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ auxDef_6338 n ∧ θ (a + b) ≠ 0

def auxDef_12635 (m : ℕ) (e : ℚ → k) (θ : auxDef_12653 n → k) (a : auxDef_12653 n) (b : auxDef_246 n m) :
    k :=
  e (auxDef_2073 (auxDef_8180 b) (m • a)) * θ (m • a + auxDef_8180 b)

end aux_sym_4781.AuxNs5210

namespace aux_sym_4781.AuxNs5210

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def linearMapDef_105 {k : Type} [Field k] (E : ℚ → k) (θ : auxDef_12653 n → k) (g : k → k) (N : ℕ)
    (U : auxDef_12653 n →ₗ[ℚ] auxDef_12653 n) : Prop :=
  (∀ l ∈ auxDef_6338 n, U l ∈ auxDef_6338 n) ∧ ∀ a, N • a ∈ auxDef_6338 n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ auxDef_6338 n → g (E (auxDef_2073 a b)) = E (auxDef_2073 (U a) (U b))

end

end aux_sym_4781.AuxNs5210

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldDef_80} {e : auxDef_6726 →+* ℂ} {B : AuxNs4790 M}
    {w : B.X ⟶ B.X}
  {j : auxDef_5114 (Fin g) →+ AuxNs5425 B (e.comp (algebraMap M auxDef_6726))} {σ : RingAut ℂ}

def _root_.aux_sym_4781.AuxNs3047.matrixDef_41 {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end aux_sym_4781.AuxNs5210

end

namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def auxDef_13039 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end aux_sym_4781.AuxNs5210

namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem eval_eq_of_mvpoly_lem_38 {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end aux_sym_4781.AuxNs5210
