import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixComplexExp5

open Module Matrix AuxNs2092.K aux_sym_1701
open AuxNs1944
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4240

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AuxStruct297} [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

theorem eq_of_matrix_complex_lem_75 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : aux_sym_6119 (Fin g) 8) (h : Ω.IsSymm) :
    MatrixComplexNs3.null Ω b = ex ((aux_sym_9366 b).1 ⬝ᵥ (aux_sym_9366 b).2 : ℚ) * aux_sym_4578 Ω (aux_sym_152 (aux_sym_9366 b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : aux_sym_822 (aux_sym_152 (aux_sym_9366 b)).1 = x := funext fun i => by simp [hx, aux_sym_822, aux_sym_152, aux_sym_9366]
  have a₂ : aux_sym_822 (aux_sym_152 (aux_sym_9366 b)).2 = y := funext fun i => by simp [hy, aux_sym_822, aux_sym_152, aux_sym_9366]
  have a₃ : (((aux_sym_9366 b).1 ⬝ᵥ (aux_sym_9366 b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, aux_sym_9366, dotProduct]
  rw [aux_sym_4578, AuxNs2092.K.aux_sym_153, aux_sym_5201, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end aux_sym_4240

end
