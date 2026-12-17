import Proofs.Matrix.MatrixSubmoduleSubgroup3
import Proofs.NumberField.NumberFieldMatrixFinrank2
import Proofs.NumberField.NumberFieldMvpolyMatrix40
import Proofs.NumberField.NumberFieldMvpolyMatrix33

namespace AuxNs4304

open AuxNs2092.K aux_sym_1701 Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure AuxNs4201 (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def aux_decl_599 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def aux_sym_4365 [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def matrixComplexDerivDef_28 (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure AuxNs3983.AuxNs4443 (X : AuxNs3983 g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → aux_sym_6119 (Fin g) N → V (Fin g) → ℂ
  aux_sym_2660 : ∀ s b, AuxNs3529 X.Ω X.lattice (N ^ 2) (form s b)
  aux_sym_8979 : ∀ b a, form 1 b a = aux_sym_296 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : aux_sym_9092 (Fin g), (a : aux_sym_9092 (Fin g) ⧸ X.lattice) ∈ X.aux_decl_66 →
    ∃ p : aux_sym_6119 (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, AuxNs352 i (s ∘ p) fun b => form s b (aux_sym_152 a)

noncomputable def AuxNs3983.AuxNs4443.trace {X : AuxNs3983 g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.AuxNs4443 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → aux_sym_6119 (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def auxDef_1989 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def auxDef_13393 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def auxDef_14108 (e : ℕ → ℕ) (n r : ℕ) : ℕ := AuxNs6749.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def auxDef_10069 (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end AuxNs4304
