import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

variable {g : ℕ} {p q : Type} [DecidableEq q]

private lemma matrix_eq_of_mvpoly_lem_2 (Hp : p → p → MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ) (J : AuxNs196 g ℝ) :
    mvpolyMatrixDef_2 (fun a b : p × q => if a.2 = b.2 then Hp a.1 b.1 else 0) J =
      blockDiagonal fun _ : q => mvpolyMatrixDef_2 Hp J := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [mvpolyMatrixDef_2, blockDiagonal_apply]
  · simp [mvpolyMatrixDef_2, blockDiagonal_apply, h]

private lemma matrix_eq_of_norm_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Matrix p p ℝ) (x w : E) :
    aux_sym_1133 ℝ (fun y => blockDiagonal fun _ : q => F y) x w = blockDiagonal fun _ : q => aux_sym_1133 ℝ F x w := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [aux_sym_1133, blockDiagonal_apply]
  · simp [aux_sym_1133, blockDiagonal_apply, h]

private lemma matrix_eq_lem_251 (M : Matrix p p ℝ) :
    (blockDiagonal fun _ : q => M) = kroneckerMap (fun x y => x * y) M (1 : Matrix q q ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h : k = l
  · subst h
    simp [blockDiagonal_apply, kroneckerMap_apply]
  · simp [blockDiagonal_apply, kroneckerMap_apply, one_apply, h]

theorem aux_lem_1394 : matrixDef_11 := by
  intro g p q _ _ _ _ R
  refine ⟨{ ρ := { toFun := fun γ => blockDiagonal fun _ : q => R.ρ γ
                   map_one' := by simp only [map_one]; exact blockDiagonal_one
                   map_mul' := fun a b => by simp only [map_mul]; exact blockDiagonal_mul _ _ }
            aux_sym_9310 := { toFun := fun a => blockDiagonal fun _ : q => R.aux_sym_9310 a
                              map_add' := fun a b => by simp only [map_add]; exact blockDiagonal_add _ _
                              map_smul' := fun c a => by
                                simp only [map_smul, RingHom.id_apply]; exact blockDiagonal_smul c (fun _ : q => R.aux_sym_9310 a) }
            Hp := fun a b => if a.2 = b.2 then R.Hp a.1 b.1 else 0
            pos := ?_, inv := ?_, aux_sym_1508 := ?_ }, fun γ => rfl, fun a => rfl⟩
  · intro v aux_sym_6589
    rw [matrix_eq_of_mvpoly_lem_2, matrix_eq_lem_251]
    exact (R.pos v aux_sym_6589).kronecker PosDef.one
  · intro γ v aux_sym_6589
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [matrix_eq_of_mvpoly_lem_2, matrix_eq_of_mvpoly_lem_2, blockDiagonal_map _ _ (Int.cast_zero),
      blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, R.inv γ v aux_sym_6589]
  · intro v aux_sym_6589 w
    simp only [matrix_eq_of_mvpoly_lem_2, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matrix_eq_of_norm_lem, ← blockDiagonal_mul, R.aux_sym_1508 v aux_sym_6589 w]

end aux_sym_9078.aux_sym_5475
