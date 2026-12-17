module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule39

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open MvPolynomial Matrix aux_sym_5167.aux_sym_6953.AuxNs41

private structure AuxNs4551 (c B : Type) [CommRing B] where
  aux_sym_6674 : ℕ
  aux_sym_3327 : ℕ
  fld_1712 : Fin aux_sym_6674 → ℤ
  fld_2100 : Fin aux_sym_3327 → ℤ
  mat : Matrix (Fin aux_sym_6674) (Fin aux_sym_3327) (MvPolynomial c B)
  isHomogeneous : mvpolyMatrixDef_21 fld_1712 fld_2100 mat

namespace AuxNs4551

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → mvpolyMatrixDef_21 ta tb D)
  (aux_sym_5024 : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n aux_sym_6077 D', P (j + 1) b n tb aux_sym_6077 D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP aux_sym_5024 in
private theorem aux_lem_2432 (j : ℕ) (M : AuxNs4551 c B) :
    ∃ (n : ℕ) (aux_sym_6077 : Fin n → ℤ) (D' : Matrix (Fin M.aux_sym_3327) (Fin n) (MvPolynomial c B)),
      mvpolyMatrixDef_21 M.fld_2100 aux_sym_6077 D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.aux_sym_6674 M.aux_sym_3327 M.fld_1712 M.fld_2100 M.mat →
          P (j + 1) M.aux_sym_3327 n M.fld_2100 aux_sym_6077 D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.aux_sym_6674 M.aux_sym_3327 M.fld_1712 M.fld_2100 M.mat
  · obtain ⟨n, aux_sym_6077, D', hD', aux_sym_5181⟩ := aux_sym_5024 j h.1 _ _ _ _ _ h.2
    refine ⟨n, aux_sym_6077, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (aux_sym_5181 v).1⟩⟩
    rw [← mulVec_mulVec, (aux_sym_5181 _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj h_step_48230 => (h ⟨hj, h_step_48230⟩).elim⟩

private def next (j : ℕ) (M : AuxNs4551 c B) : AuxNs4551 c B where
  aux_sym_6674 := M.aux_sym_3327
  aux_sym_3327 := (aux_lem_2432 hP aux_sym_5024 j M).choose
  fld_1712 := M.fld_2100
  fld_2100 := (aux_lem_2432 hP aux_sym_5024 j M).choose_spec.choose
  mat := (aux_lem_2432 hP aux_sym_5024 j M).choose_spec.choose_spec.choose
  isHomogeneous := (aux_lem_2432 hP aux_sym_5024 j M).choose_spec.choose_spec.choose_spec.1

private theorem mvpoly_matrix_eq_zero_lem (j : ℕ) (M : AuxNs4551 c B) :
    M.mat * (show Matrix (Fin M.aux_sym_3327) (Fin (next hP aux_sym_5024 j M).aux_sym_3327) (MvPolynomial c B) from
      (next hP aux_sym_5024 j M).mat) = 0 ∧
      (j < r → P j M.aux_sym_6674 M.aux_sym_3327 M.fld_1712 M.fld_2100 M.mat →
        P (j + 1) M.aux_sym_3327 (next hP aux_sym_5024 j M).aux_sym_3327 M.fld_2100 (next hP aux_sym_5024 j M).fld_2100
          (next hP aux_sym_5024 j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP aux_sym_5024 j M).mat *ᵥ z = v) :=
  (aux_lem_2432 hP aux_sym_5024 j M).choose_spec.choose_spec.choose_spec.2

private def auxDef_225 (M : AuxNs4551 c B) : ℕ → AuxNs4551 c B
  | 0 => M
  | j + 1 => next hP aux_sym_5024 j (auxDef_225 M j)

private theorem aux_lem_6830 (M : AuxNs4551 c B)
    (hM : P 0 M.aux_sym_6674 M.aux_sym_3327 M.fld_1712 M.fld_2100 M.mat) :
    ∀ j ≤ r, P j (auxDef_225 hP aux_sym_5024 M j).aux_sym_6674 (auxDef_225 hP aux_sym_5024 M j).aux_sym_3327
      (auxDef_225 hP aux_sym_5024 M j).fld_1712 (auxDef_225 hP aux_sym_5024 M j).fld_2100
      (auxDef_225 hP aux_sym_5024 M j).mat
  | 0, _ => hM
  | j + 1, hj => ((mvpoly_matrix_eq_zero_lem hP aux_sym_5024 j _).2 hj (aux_lem_6830 M hM j (by omega))).1

private def auxDef_91 (M : AuxNs4551 c B) : AuxNs5437 c B where
  rank j := (auxDef_225 hP aux_sym_5024 M j).aux_sym_6674
  twist j := (auxDef_225 hP aux_sym_5024 M j).fld_1712
  diff j := (auxDef_225 hP aux_sym_5024 M j).mat
  homogeneous j := (auxDef_225 hP aux_sym_5024 M j).isHomogeneous
  diff_mul_diff j := (mvpoly_matrix_eq_zero_lem hP aux_sym_5024 j _).1

end AuxNs4551

open AuxNs4551 in
theorem aux_lem_8735 : mvpolyMatrixDef_9 := by
  intro c B _ r P hP aux_sym_5024 a b ta tb D hD
  let M : AuxNs4551 c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨auxDef_91 hP aux_sym_5024 M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v aux_sym_6589 => ?_,
    aux_lem_6830 hP aux_sym_5024 M hD⟩
  exact ((mvpoly_matrix_eq_zero_lem hP aux_sym_5024 j _).2 hj (aux_lem_6830 hP aux_sym_5024 M hD j hj.le)).2 v aux_sym_6589

end aux_sym_5167.aux_sym_6953.AuxNs3439
