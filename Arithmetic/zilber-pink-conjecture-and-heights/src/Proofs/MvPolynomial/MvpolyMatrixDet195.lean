import Proofs.MvPolynomial.MvpolyMatrixDetDefs14

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n : ℕ}

def aux_sym_3836 {R ι : Type} [Zero R] (n : ℕ) (v : ι → R) : Matrix ι (Fin (n + 1)) R := Matrix.of fun i => Fin.cons (v i) 0
def aux_sym_6360 (y : Fin n → ℂ) : aux_sym_3628 (n + 1) := diagonal (Fin.cons 0 fun j => log (y j) / (Real.pi * I))
def aux_sym_178 (p : complexDef_126 g n) : aux_sym_3628 (g + (n + 1)) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 (aux_sym_3836 n p.2.1) (aux_sym_3836 n p.2.1)ᵀ (aux_sym_6360 p.2.2))
def aux_sym_1326 (n : ℕ) : Sub (n + 1) := Submodule.span ℚ {single 0 0 1}
def aux_sym_10990 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_6975 g → ℚ)) (v₀ : aux_sym_6975 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (complexDef_126 g n) := {p | p.1 ∈ aux_sym_108 𝔥 ∧
      (∃ v ∈ submoduleDef_84 ℝ (B : Set (aux_sym_6975 g → ℚ)), p.2.1 = aux_sym_5201 p.1 fun i => (v₀ i : ℝ) + v i) ∧
      ∃ w ∈ submoduleDef_84 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => aux_sym_2758 ((w₀ j : ℂ) + w j)}
def auxDef_7539 : Prop := ∀ g n M c 𝒯, aux_sym_8606 g M c 𝒯 → ∀ D : AuxNs462 g (n + 1) M (aux_sym_1326 n),
  (∀ S', (S' ⊆ up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_decl g n) ∧ D.aux_sym_1043 S') ↔ ∃ 𝔥 B v₀ L w₀, (aux_sym_108 𝔥).Nonempty ∧
    (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧ S' = up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_sym_10990 𝔥 B v₀ L w₀)) ∧
  ∃ 𝔥 T, aux_sym_7570 𝔥 T ∧ aux_decl_215 g (aux_sym_1326 n) ≤ 𝔥 ∧ up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 (aux_decl g n) = aux_sym_1032 (aux_sym_5353 g (n + 1) M) (aux_sym_179 𝔥 T) ∧
    aux_sym_5355 𝔥 T = g * (g + 1) / 2 + g + n + 1
def aux_decl_318 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) : ℂ := (fun j => (v (.inr j) : ℂ)) ⬝ᵥ aux_sym_5201 τ v
def aux_sym_10603 (m : ℕ) (f : aux_sym_3628 g → (Fin g → ℂ) → ℂ) (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) : ℂ := f τ (aux_sym_5201 τ v) * aux_sym_2758 (-(m * aux_decl_318 τ v))
def matrixDetSubgroupDef_3 (Γ : Subgroup (aux_sym_5458 g)) (k m : ℕ) (u : aux_sym_3628 g → (aux_sym_6975 g → ℝ) → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ τ ∈ aux_sym_5808 g, ∀ v, u (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ v) = (den γ.1 τ).det ^ k * u τ v) ∧
  (∀ τ ∈ aux_sym_5808 g, ∀ v, ∀ l : aux_sym_6975 g → ℤ, u τ (v + fun i => (l i : ℝ)) =
    aux_sym_2758 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ v : ℝ)) * u τ v) ∧
  ∀ (γ : aux_sym_5458 g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ aux_sym_5808 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ v, ‖u (aux_sym_47 γ.1 τ) v‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k
def matrixSubgroupComplexDef_3 : Prop := ∀ g, (∀ τ ∈ aux_sym_5808 g, Function.Surjective (aux_sym_5201 τ) ∧ ∀ (γ : aux_sym_5458 g) v,
    complexDef_180 γ.1 τ (aux_sym_5201 τ v) = aux_sym_5201 (aux_sym_47 γ.1 τ) (toR (aux_sym_345 γ.1) *ᵥ v)) ∧
  ∀ (Γ : Subgroup (aux_sym_5458 g)) k m f, MatrixDetSubgroupStruct Γ k m f ↔
    DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
      {p | Matrix.of p.1 ∈ aux_sym_5808 g} ∧ matrixDetSubgroupDef_3 Γ k m (aux_sym_10603 m f)

theorem aux_eq_lem_5497 {R ι : Type} [CommRing R] [Fintype ι] (p q : ι → R) :
    (aux_sym_3836 n q)ᵀ * aux_sym_3836 n p = (q ⬝ᵥ p) • single 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [aux_sym_3836, Matrix.mul_apply, dotProduct, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem eq_of_matrix_lem_222 {R ι κ : Type} [CommRing R] [Fintype ι] (A : Matrix κ ι R) (p : ι → R) : A * aux_sym_3836 n p = aux_sym_3836 n (A *ᵥ p) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [aux_sym_3836, Matrix.mul_apply, Matrix.mulVec, dotProduct]
theorem aux_eq_lem_14184 {R ι : Type} [AddZeroClass R] (p q : ι → R) : aux_sym_3836 n (p + q) = aux_sym_3836 n p + aux_sym_3836 n q := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [aux_sym_3836]
theorem aux_eq_lem_9478 {R S ι : Type} [Zero R] [Zero S] (f : R → S) (h : f 0 = 0) (p : ι → R) :
    (aux_sym_3836 n p).map f = aux_sym_3836 n fun i => f (p i) := by
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [aux_sym_3836, h]
theorem eq_of_complex_lem_151 (τ : aux_sym_3628 g) (v : aux_sym_6975 g → ℝ) (y : Fin n → ℂ) :
    aux_sym_178 (τ, aux_sym_5201 τ v, y) = aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_6360 y + aux_decl_318 τ v • single 0 0 1) := by
  have a : aux_sym_9036 τ * aux_sym_267 (aux_sym_3836 n v) = aux_sym_3836 n (aux_sym_5201 τ v) := by rw [aux_sym_267, aux_eq_lem_9478 _ ofReal_zero, eq_of_matrix_lem_222]; rfl
  have b : aux_sym_267 (aux_sym_3836 n v).toRows₂ = aux_sym_3836 n fun j => (v (.inr j) : ℂ) := aux_eq_lem_9478 _ ofReal_zero fun j => v (.inr j)
  rw [aux_sym_283, a, b, aux_eq_lem_5497, aux_eq_lem_5497, dotProduct_comm (aux_sym_5201 τ v), aux_sym_178, aux_decl_318]
  congr 2
  module

end aux_sym_2832.aux_sym_220
