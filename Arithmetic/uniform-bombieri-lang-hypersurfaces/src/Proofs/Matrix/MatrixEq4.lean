module

public import Proofs.Measure.MeasurePolyMatrixDefs3
public import Proofs.Finset.SubalgebraFinsetIndicatorLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_6199 : (auxDef_7944 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem aux_eq_lem_10260 (a : K) : (auxDef_7944 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem aux_eq_lem_353 : auxDef_7944 (K := K) OnePoint.infty = aux_sym_4088 auxDef_1167 auxDef_6312 1 := by
  refine Subtype.ext ?_
  simp only [aux_eq_lem_6199, aux_sym_4088, Matrix.SpecialLinearGroup.coe_mul]
  simp [auxDef_1167, auxDef_6312]

theorem aux_eq_zero_lem_439 (g : SpecialLinearGroup (Fin 2) K) : ((auxDef_7944 (aux_sym_177 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  unfold aux_sym_177
  split_ifs with h <;>
    simp [aux_eq_lem_6199, aux_eq_lem_10260, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem aux_eq_lem_7902 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, aux_sym_177 (g 0 0) (g 1 0) = s ∧ aux_sym_177 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [aux_sym_177], by simp [aux_sym_177]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨auxDef_1167 a, by simp [aux_sym_177, auxDef_1167], by simp [aux_sym_177, auxDef_1167]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], ?_⟩, by simp [aux_sym_177], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [aux_sym_177, hab, mul_right_comm _ b]

theorem aux_eq_zero_lem_814 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : aux_decl_795 u (0 : M.F) = 0 := aux_eq_lem_9383 fun a => by
  rw [aux_sym_6440.aux_sym_8603]
  split_ifs
  exacts [Stab.top _, Stab.aux_decl_417 _]

theorem aux_eq_lem_15067 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {T : M.Sub Unit} (h : Stab u.1 T) : aux_decl_795 u (aux_sym_6440.aux_sym_294 T) = aux_sym_6440.aux_sym_294 T :=
  aux_eq_lem_9383 fun a => by
    rw [aux_sym_6440.aux_sym_4019]
    split_ifs
    exacts [Stab.top _, h, Stab.aux_decl_417 _]

theorem aux_lem_22052 (u : M.toAuxStruct26.subalgebraDef_25ˣ) {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6440.aux_sym_9799 (aux_decl_795 u x) (aux_decl_795 u x') := by
  rw [aux_sym_6440.aux_sym_9799, ← aux_eq_lem_14028, h, aux_eq_zero_lem_814]

theorem aux_lem_23458 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : aux_sym_6440.AuxNs6352 x x' T) : aux_sym_6440.AuxNs6352 (aux_decl_795 u x) (aux_decl_795 u x') T := by
  rwa [aux_sym_6440.AuxNs6352, ← aux_eq_lem_15067 hT, aux_eq_lem_12867, aux_eq_lem_12867]
end aux_sym_4249.aux_sym_1256
