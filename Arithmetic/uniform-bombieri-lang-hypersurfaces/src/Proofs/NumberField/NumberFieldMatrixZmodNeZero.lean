module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem matrix_zmod_ne_zero_of_prime_lem_2 {p : ℕ} [Fact p.Prime] (g : SL(2, ZMod p)) (h1 : g ≠ 1) (h2 : g ≠ -1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ g.1.mulVec a ≠ a ∧ g.1.mulVec a ≠ -a := by
  by_contra! hcon
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = v 1) ∨
      (g.1 0 0 * v 0 + g.1 0 1 * v 1 = -v 0 ∧ g.1 1 0 * v 0 + g.1 1 1 * v 1 = -v 1) := by
    intro v aux_sym_6589
    have aux_sym_10077 : ∀ i, g.1.mulVec v i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := fun i => by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : g.1.mulVec v = v
    · exact Or.inl ⟨by rw [← aux_sym_10077, h], by rw [← aux_sym_10077, h]⟩
    · have h' := hcon v aux_sym_6589 h
      exact Or.inr ⟨by rw [← aux_sym_10077, h', Pi.neg_apply], by rw [← aux_sym_10077, h', Pi.neg_apply]⟩
  have aux_sym_5270 := key ![1, 0] (fun h => by simpa using congrFun h 0)
  have aux_sym_5336 := key ![0, 1] (fun h => by simpa using congrFun h 1)
  have aux_sym_5555 := key ![1, 1] (fun h => by simpa using congrFun h 0)
  simp at aux_sym_5270 aux_sym_5336 aux_sym_5555
  have hc : g.1 1 0 = 0 := by rcases aux_sym_5270 with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
  have hb : g.1 0 1 = 0 := by rcases aux_sym_5336 with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  rw [hb, hc, add_zero, zero_add] at aux_sym_5555
  rcases aux_sym_5555 with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · refine h1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · refine h2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

end AuxNs3019
