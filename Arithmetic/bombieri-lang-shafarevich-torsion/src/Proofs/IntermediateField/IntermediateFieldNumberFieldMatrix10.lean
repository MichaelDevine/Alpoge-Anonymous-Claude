import Proofs.Galois.GaloisIntermediateFieldMatrix

noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def aux_sym_10647 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, aux_sym_3395 B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • aux_sym_3395 A - aux_sym_3395 B) * Y).trace = 0
def matrixTraceDef_3 (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def aux_sym_1099 (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def aux_sym_6519 (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def aux_decl_845 (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * aux_sym_4062 x = aux_sym_4062 x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def aux_sym_2926 {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def aux_sym_5049 {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def aux_sym_9569 (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure aux_sym_6649 (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, matrixDef_177 J x → x ∈ C
  aux_sym_5619 : aux_decl_845 J = aux_sym_6519 C {0}
  nd : matrixTraceDef_3 (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (aux_sym_5497 (aux_sym_2926 J) (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, aux_sym_5049 x ∈ W ↔ x ∈ aux_decl_461 (C : Set (Matrix ι ι ℚ))

def aux_sym_1531 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (aux_sym_4578 E J θ → aux_sym_4578 E J (s • θ)) ∧ (∀ g, auxDef_13887 g E θ → auxDef_13887 g E (s • θ)) ∧
  ∀ k Q, AuxNs181 E θ k Q → AuxNs181 E (s • θ) k Q

def aux_sym_753 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), aux_sym_4578 E J θ → auxDef_13887 g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (aux_sym_8482 c) ∈ k ∧ IsIntegral ℤ (θ (aux_sym_8482 c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (aux_sym_8482 c))‖ ≤ Real.exp η) →
  AuxNs188 k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def aux_sym_8961 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, aux_sym_165 (aux_sym_2926 E) (aux_sym_5049 x) (aux_sym_5049 y) = (xᵀ * aux_sym_4062 (aux_sym_3395 E) * y).trace ∧ aux_sym_2926 x *ᵥ aux_sym_5049 y = aux_sym_5049 (x * y)) ∧
  (aux_sym_7951 E J → aux_sym_7951 (aux_sym_2926 E) (aux_sym_2926 J)) ∧ (Std E → Std (aux_sym_2926 E)) ∧ (aux_sym_4578 E J θ → aux_sym_4578 (aux_sym_2926 E) (aux_sym_2926 J) (aux_sym_9569 θ)) ∧
  (∀ k η, AuxNs188 k θ η → AuxNs188 k (aux_sym_9569 θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, AuxNs415 E θ N σ u → AuxNs415 (aux_sym_2926 E) (aux_sym_9569 θ) N σ (aux_sym_2926 u)

def aux_sym_6736 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  aux_sym_1099 (aux_sym_1099 (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, aux_sym_4062 x ∈ aux_decl_461 (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ aux_decl_461 (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ aux_sym_1099 (U : Set (Matrix ι ι ℚ)), (aux_sym_4062 B * Y).trace = 0

def aux_sym_10725 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → aux_sym_270 (U : Set (Matrix ι ι ℚ)) X → aux_sym_270 (aux_sym_1099 (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (matrixTraceDef_3 (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, aux_sym_10647 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def aux_sym_8426 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → aux_sym_270 U X → aux_sym_270 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → aux_sym_270 {x | auxDef_7669 E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), aux_sym_270 (U : Set (Matrix ι ι ℚ)) X → aux_sym_270 (U' : Set (Matrix ι ι ℚ)) X →
    aux_sym_270 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    aux_sym_270 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ aux_sym_270 (aux_sym_6519 (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def AuxNs187 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ AuxNs1940 N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, aux_sym_3395 B ∈ U ∧ AuxNs1940 N A B) → aux_sym_3395 A ∈ U

def matrixDetTraceDef_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), matrixSubmoduleDef (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, aux_sym_3395 x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, aux_sym_3395 x ∈ 𝔫 → (∀ y, aux_sym_3395 y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def aux_sym_10280 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), aux_sym_7951 E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, aux_sym_4062 P *ᵥ x ∈ W) ∧ (∀ x ∈ W, aux_sym_4062 P *ᵥ x = x) ∧
    (∀ x y, aux_sym_165 E (aux_sym_4062 P *ᵥ x) y = aux_sym_165 E x (aux_sym_4062 P *ᵥ y)) ∧ P ∈ aux_decl_845 J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def AuxNs119 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), aux_sym_7951 E J → ∃ C, aux_sym_6649 J C

def aux_sym_2639 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), aux_sym_4578 E J θ → AuxNs188 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  aux_sym_6649 J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → AuxNs181 E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * aux_sym_3395 E * w').trace = z

def aux_sym_6929 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), aux_sym_7951 E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → aux_sym_6649 J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * aux_sym_3395 E * y).trace = (xᵀ * aux_sym_3395 E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (aux_sym_3395 z) = aux_sym_3395 z') ∧
    ∀ (N : ℤ) u, matrixDef_165 J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (aux_sym_3395 u) = aux_sym_3395 (u + N • m)

def aux_sym_3065 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), aux_sym_4578 E J θ → AuxNs188 k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  matrixSubmoduleDef (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, matrixDef_177 J x) → aux_sym_10647 (𝔫 : Set (Matrix ι ι ℚ)) q →
  AuxNs181 E θ k (fun N u => matrixDef_165 J N u ∧ matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  aux_sym_270 (aux_decl_845 J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, aux_sym_10647 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def aux_sym_849 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def aux_sym_5369 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def aux_sym_4354 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def aux_sym_10335 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end aux_sym_2859
