import Mathlib

noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def aux_sym_2758 (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def aux_sym_165 (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def aux_sym_1914 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := aux_sym_165 E (J *ᵥ x) x
def aux_sym_529 (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def aux_sym_53 (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure aux_sym_7951 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  aux_sym_3752 : Eᵀ = -E
  aux_sym_3790 : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, aux_sym_165 E (J *ᵥ x) y = aux_sym_165 E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < aux_sym_1914 E J x

def aux_sym_1065 (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => aux_sym_2758 (aux_sym_165 E y p / 2) * f (p + y)
def aux_sym_13 (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure aux_sym_8435 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  aux_sym_6188 : ∀ q w, Differentiable ℂ fun t : ℂ =>
    aux_sym_1065 E q f (aux_sym_13 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ)

structure aux_sym_4578 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  aux_sym_5331 : aux_sym_7951 E J
  aux_sym_5811 : aux_sym_8435 E J θ
  aux_sym_5201 : ∀ a : ι → ℤ, aux_sym_1065 E (aux_sym_529 a) θ = θ ∨ aux_sym_1065 E (aux_sym_529 a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def aux_sym_8482 (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def auxDef_13887 (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (aux_sym_1065 E (aux_sym_8482 c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * aux_sym_1065 E (aux_sym_8482 c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        aux_sym_1065 E (aux_sym_8482 c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * aux_sym_1065 E (aux_sym_8482 c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure AuxNs188 (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (aux_sym_53 N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (aux_sym_53 N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (aux_sym_53 2 a) ∈ k
  ne : ∃ a, θ (aux_sym_53 2 a) ≠ 0

def AuxNs415 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (aux_sym_53 N a)) = κ * aux_sym_1065 E (aux_sym_53 2 e) θ (aux_sym_53 N (u *ᵥ a))) ∧
  ∀ a b, σ (aux_sym_2758 (aux_sym_165 E (aux_sym_53 N a) (aux_sym_53 N b) / 2)) = aux_sym_2758 (aux_sym_165 E (aux_sym_53 N (u *ᵥ a)) (aux_sym_53 N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = aux_sym_529 a}
def aux_sym_5497 (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, aux_sym_165 E y (aux_sym_529 a) = z

def aux_sym_3395 (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def aux_sym_4062 (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def aux_decl_461 (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (aux_sym_4062 '' U)
structure AuxNs244 (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  aux_sym_8686 : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def AuxNs313 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, AuxNs244 U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (aux_sym_3395 z) = aux_sym_3395 z'
def aux_sym_270 (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = aux_sym_3395 z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def auxDef_7669 (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * aux_sym_3395 E + aux_sym_3395 E * x = 0
def auxDef_13 (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * aux_sym_4062 x - aux_sym_4062 x * J ∈ aux_decl_461 U
def matrixDef_177 (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ aux_decl_461 (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def matrixSubmoduleDef (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure aux_sym_7570 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, auxDef_7669 E x
  mem : J ∈ aux_decl_461 (𝔥 : Set (Matrix ι ι ℚ))
  aux_sym_1508 : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, matrixDef_177 J (x * y - y * x)
def AuxNs1940 (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def matrixDef_165 (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * aux_sym_4062 (aux_sym_3395 ψ) = aux_sym_4062 (aux_sym_3395 ψ) * J → AuxNs1940 N (u * ψ) (ψ * u)
def matrixDef_115 (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, aux_sym_3395 x ∈ U → ∃ x' : Matrix ι ι ℤ, aux_sym_3395 x' ∈ U ∧ AuxNs1940 N (u * x) (x' * u)
structure MatrixStruct2 (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  aux_sym_3853 : matrixSubmoduleDef (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, matrixDef_177 J x
  aux_sym_1028 : ∀ x y, matrixDef_177 J x → matrixDef_177 J y → x * y - y * x ∈ 𝔫

end aux_sym_2859
