import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixLinearMapRingHom4
import Proofs.Matrix.MatrixDetComplexEq28

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs2224
open aux_sym_9078 Matrix Complex
open aux_sym_9078.aux_sym_5475 (auxDef_2845)
open aux_sym_3620.P (aux_sym_2711 aux_sym_3994)
open aux_sym_2832 (aux_sym_358 aux_sym_5578)
variable {g r : ℕ}

theorem term {T : aux_sym_3628 (g + r)} (h : T.IsSymm) {u a b : aux_sym_2711 (g + r)} {x y y' : aux_sym_2711 g} {m : aux_sym_2711 r}
    (hx : ∀ i, u (Fin.castAdd r i) = x i) (hm : ∀ j, u (Fin.natAdd g j) = m j) (ha : ∀ i, a (Fin.castAdd r i) = -y' i)
    (hb : ∀ i, b (Fin.castAdd r i) = y i) (h0 : ∀ j, b (Fin.natAdd g j) = 0) :
    ex (u ⬝ᵥ T *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2) = ex (m ⬝ᵥ aux_sym_9191 T *ᵥ m / 2) *
      (aux_sym_3994 ((2 * Real.pi * I) • aux_sym_5578 T *ᵥ m) x * ex (x ⬝ᵥ aux_sym_358 T *ᵥ x / 2 + x ⬝ᵥ y + y' ⬝ᵥ y / 2)) := by
  have : ∑ j, m j * ∑ i, T (Fin.natAdd g j) (Fin.castAdd r i) * x i =
      ∑ i, x i * ∑ j, T (Fin.castAdd r i) (Fin.natAdd g j) * m j := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h.apply]; ring
  simp only [aux_sym_3994, ex, ← exp_add, dotProduct_smul, smul_eq_mul]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, hx, hm, ha, hb, h0, mul_add, Finset.sum_add_distrib, this, aux_sym_358, aux_sym_5578, aux_sym_9191,
    submatrix_apply, mul_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib]
  ring

theorem coe : AuxNs2224 := by
  intro g r M T k h
  rw [aux_sym_3620.P.M.complex_sum_eq_lem_85, ← tsum_mul_left, aux_sym_3620.P.aux_eq_lem_13595 (show (aux_sym_358 T)ᵀ = aux_sym_358 T from h.submatrix _), aux_sym_2832.co, aux_sym_2832.aux_sym_376]
  refine tsum_congr fun n => ?_
  dsimp only [auxDef_2845]
  refine term h (fun i => ?_) (fun j => ?_) (fun i => ?_) (fun i => ?_) fun j => ?_
  · simp [sub_eq_add_neg]
  · rcases k with ⟨_ | p, c⟩
    · simp [aux_sym_192]
    · simp only [aux_sym_192, Sum.elim_inr, Fin.addCases_right, Option.elim]
      split_ifs <;> simp
  all_goals simp

end AuxNs893.C.AuxNs2224
