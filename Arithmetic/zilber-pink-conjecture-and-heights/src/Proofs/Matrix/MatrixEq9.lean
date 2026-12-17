module
public import Proofs.Measure.MeasurePolyMatrixDefs8
public import Proofs.Topology.SubalgebraFilterFinsetLe

@[expose] public section

noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 Matrix
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_eq_lem_6199 : (auxDef_7944 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem aux_eq_lem_10260 (a : K) : (auxDef_7944 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem aux_eq_lem_353 : auxDef_7944 (K := K) OnePoint.infty = aux_sym_4088 auxDef_1167 auxDef_6312 1 := by
  apply Subtype.ext
  rw [aux_eq_lem_6199]
  change _ = (auxDef_1167 (1 : K)).1 * (auxDef_6312 (-1⁻¹ : K)).1 * (auxDef_1167 (1 : K)).1
  simp [auxDef_1167, auxDef_6312]

theorem aux_eq_zero_lem_439 (g : SpecialLinearGroup (Fin 2) K) : ((auxDef_7944 (aux_sym_177 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show aux_sym_177 (g 0 0) (g 1 0) = OnePoint.infty by simp [aux_sym_177, h]]
    simp [aux_eq_lem_6199, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show aux_sym_177 (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [aux_sym_177, h]]
    simp [aux_eq_lem_10260, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem aux_eq_lem_7902 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, aux_sym_177 (g 0 0) (g 1 0) = s ∧ aux_sym_177 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [aux_sym_177], by simp [aux_sym_177]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨auxDef_1167 a, by simp [aux_sym_177, auxDef_1167], by simp [aux_sym_177, auxDef_1167]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [aux_sym_177]
      · simp [aux_sym_177, hab]
        field_simp

theorem aux_eq_zero_lem_814 (u : M.toAuxStruct26.subalgebraDef_25ˣ) : aux_decl_795 u (0 : M.F) = 0 := aux_sym_3844.aux_eq_zero_lem_1355 _ _

theorem aux_eq_lem_15067 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {T : M.Sub Unit} (h : Stab u.1 T) : aux_decl_795 u (aux_sym_6440.aux_sym_294 T) = aux_sym_6440.aux_sym_294 T :=
  aux_eq_lem_9383 fun a => by
    rw [aux_sym_6440.aux_sym_4019]
    split_ifs
    exacts [le_top, h, (AuxStruct26.Sub.aux_eq_lem_4588 _).le]

theorem aux_lem_22052 (u : M.toAuxStruct26.subalgebraDef_25ˣ) {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6440.aux_sym_9799 (aux_decl_795 u x) (aux_decl_795 u x') := by
  unfold aux_sym_6440.aux_sym_9799 at h ⊢
  rw [← aux_eq_lem_14028, h, aux_eq_zero_lem_814]

theorem aux_lem_23458 {u : M.toAuxStruct26.subalgebraDef_25ˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : aux_sym_6440.AuxNs6352 x x' T) : aux_sym_6440.AuxNs6352 (aux_decl_795 u x) (aux_decl_795 u x') T := by
  unfold aux_sym_6440.AuxNs6352 at h ⊢
  rw [← aux_eq_lem_15067 hT, aux_eq_lem_12867, aux_eq_lem_12867]
  exact h
end aux_sym_4249.aux_sym_1256
