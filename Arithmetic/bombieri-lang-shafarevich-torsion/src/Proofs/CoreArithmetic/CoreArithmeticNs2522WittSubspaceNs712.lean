import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrank
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174
import Proofs.WittSubspace.WittSubspaceNs1178WittSubspaceNs94

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix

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

noncomputable def matrixDerivDef_6 (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure PolynomialRingsNs1366.ArtinGaloisNs2066 (X : PolynomialRingsNs1366 g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N → V (Fin g) → ℂ
  matrix_linear_eq_lem_3130 : ∀ s b, MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (form s b)
  core_arithmetic_eq_zero_lem_866 : ∀ b a, form 1 b a = core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • a) b
  value : ∀ a : PolynomialRingsStruct384 (Fin g), (a : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem →
    ∃ p : MatrixLinearNs1568 (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, PolynomialRingsRepresentsNs i (s ∘ p) fun b => form s b (linear_recurrence_eq_of_computable_lem a)

noncomputable def PolynomialRingsNs1366.ArtinGaloisNs2066.trace {X : PolynomialRingsNs1366 g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.ArtinGaloisNs2066 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def coreArithmeticDef_418 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def coreArithmeticDef_2762 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def coreArithmeticDef_2918 (e : ℕ → ℕ) (n r : ℕ) : ℕ := WittSubspaceNs1178.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def coreArithmeticDef_2118 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end CoreArithmeticNs2522
