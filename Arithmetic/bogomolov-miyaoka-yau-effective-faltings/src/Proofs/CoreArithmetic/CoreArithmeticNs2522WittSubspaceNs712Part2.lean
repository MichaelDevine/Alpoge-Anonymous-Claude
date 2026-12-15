import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44Part2
import Proofs.AbelianHeights.WittSubspaceNs1178AbelianHeightsMvpolyPart3

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure WittSubspaceNs712 (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def matrixProdDef (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def IsSubmoduleMatrixDetExistsPred2 [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def matrixDerivDef_6 (ψ : ι → MatrixStruct42 (Fin g) → ℂ) (a : MatrixStruct42 (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure PolynomialRingsNs1366.ArtinGaloisNs2066 (X : PolynomialRingsNs1366 g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → CoreArithmeticStruct10 (Fin g) N → MatrixStruct42 (Fin g) → ℂ
  matrix_linear_eq_lem_3130 : ∀ s b, MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (form s b)
  core_arithmetic_eq_zero_lem_866 : ∀ b a, form 1 b a = core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • a) b
  value : ∀ a : WittSubspaceStruct296 (Fin g), (a : WittSubspaceStruct296 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem →
    ∃ p : CoreArithmeticStruct10 (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b =>
      form s b (wittSubspaceDef_998 a)

noncomputable def PolynomialRingsNs1366.ArtinGaloisNs2066.trace {X : PolynomialRingsNs1366 g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.ArtinGaloisNs2066 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → CoreArithmeticStruct10 (Fin g) N)) (a : MatrixStruct42 (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end CoreArithmeticNs2522
