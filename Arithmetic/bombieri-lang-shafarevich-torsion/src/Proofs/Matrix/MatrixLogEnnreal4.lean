import Proofs.NumberField.NumberFieldLogEnnreal

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs3333
universe u

def auxDef_8393 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem aux_eq_lem_1963 (F : Type) [Field F] (e : ℕ) :
    aux_sym_2775 F (auxDef_8393 e) * aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e)) = aux_sym_9362 F (AuxNs4651.aux_decl_1022 e) := by
  ext k j
  simp [Matrix.mul_apply, aux_sym_2775, aux_sym_8832, aux_sym_10033.auxDef_4167, auxDef_8393]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem matrix_eq_lem_175 (F : Type) [Field F] (e : ℕ) :
    (aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e))).transpose * aux_sym_9362 F (aux_sym_8832 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, Matrix.one_apply, eq_comm]

theorem eq_of_matrix_lem_747 {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).aux_sym_254 t = A := by
  rw [AuxStruct26.Sub.aux_eq_lem_126]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).aux_sym_254 t = (((⊥ : M.Sub κ).aux_sym_254 t).map t).map s := by
        rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.aux_lem_78]
    _ ≤ (⊥ : M.Sub κ).map s := AuxStruct26.Sub.aux_lem_91 s ((AuxStruct26.Sub.of_matrix_lem t).l_u_le ⊥)
    _ = ⊥ := AuxStruct26.Sub.eq_of_matrix_lem_14 s

theorem log_card_le_lem_72 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * aux_sym_9945 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, aux_sym_9945]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end AuxNs3333

open AuxNs3333 in
theorem aux_lem_23083 : AuxNs3333 := by
  intro A e S hS
  have hY : A.B.toAuxStruct53.AuxNs457 (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))) := AuxStruct26.AuxNs457.map _ hS
  have hX : S.map (aux_sym_9362 A.F (AuxNs4651.aux_decl_1022 e)) =
      (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))).map (aux_sym_2775 A.F (auxDef_8393 e)) := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_1963]
  have cut := A.dg.cut _ hY
  rw [eq_of_matrix_lem_747 (matrix_eq_lem_175 A.F e)] at cut
  have left := A.dg.nonpos _ (AuxStruct26.AuxNs457.map (aux_sym_9362 A.F (aux_sym_2340 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 (Fin 1) (Fin e)) (S.map (aux_sym_9362 A.F (aux_sym_8832 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := log_card_le_lem_72 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
