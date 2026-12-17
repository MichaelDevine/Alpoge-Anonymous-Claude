import Mathlib
import Proofs.Matrix.MatrixDetFinrank24

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_6929

section h_step_31894
variable {Z : Type} [Group Z]

noncomputable def subgroupDef_56 (A B : Subgroup Z) : ℚ := (B.relIndex A : ℚ) / (A.relIndex B : ℚ)

def subgroupDef_20 (A B : Subgroup Z) : Prop := B.relIndex A ≠ 0 ∧ A.relIndex B ≠ 0

theorem of_subgroup_lem_14 {A B : Subgroup Z} (h : subgroupDef_20 A B) : subgroupDef_20 B A := ⟨h.2, h.1⟩

theorem of_subgroup_lem {A B C : Subgroup Z} (h : subgroupDef_20 A B) (h' : subgroupDef_20 B C) : subgroupDef_20 A C :=
  ⟨Subgroup.relIndex_ne_zero_trans h'.1 h.1, Subgroup.relIndex_ne_zero_trans h.2 h'.2⟩

theorem eq_of_subgroup_lem_10 (D A B : Subgroup Z) (hA : D ≤ A) (hB : D ≤ B) (hDA : D.relIndex A ≠ 0) :
    subgroupDef_56 A B = (D.relIndex A : ℚ) / (D.relIndex B : ℚ) := by
  have e1 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) A (le_inf hA hB) inf_le_left
  have e2 := Subgroup.relIndex_mul_relIndex D (A ⊓ B) B (le_inf hA hB) inf_le_right
  rw [Subgroup.inf_relIndex_left] at e1
  rw [Subgroup.inf_relIndex_right] at e2
  have hx : (D.relIndex (A ⊓ B) : ℚ) ≠ 0 := by
    intro h0
    apply hDA
    rw [← e1]
    simp only [Nat.cast_eq_zero] at h0
    simp [h0]
  unfold subgroupDef_56
  rw [← e1, ← e2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hx]

theorem eq_of_subgroup_lem_19 {A B C : Subgroup Z} (h : subgroupDef_20 A B) (h' : subgroupDef_20 B C) :
    subgroupDef_56 A B * subgroupDef_56 B C = subgroupDef_56 A C := by
  have hAC := of_subgroup_lem h h'
  set D := A ⊓ B ⊓ C with hD
  have dA : D.relIndex A ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero (by simp [Subgroup.relIndex_self]) h.1) hAC.1
  have h_step_10505 : D.relIndex B ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero h.2 (by simp [Subgroup.relIndex_self])) h'.1
  have aux_sym_9486 : D.relIndex C ≠ 0 :=
    Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero hAC.2 h'.2) (by simp [Subgroup.relIndex_self])
  have aux_sym_966 : D ≤ A := inf_le_left.trans inf_le_left
  have h_step_35810 : D ≤ B := inf_le_left.trans inf_le_right
  have h_step_748 : D ≤ C := inf_le_right
  rw [ eq_of_subgroup_lem_10 D A B aux_sym_966 h_step_35810 dA, eq_of_subgroup_lem_10 D B C h_step_35810 h_step_748 h_step_10505, eq_of_subgroup_lem_10 D A C aux_sym_966 h_step_748 dA]
  have : (D.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h_step_10505
  field_simp

theorem eq_of_subgroup_lem_14 {A B : Subgroup Z} (h : subgroupDef_20 A B) : subgroupDef_56 A B * subgroupDef_56 B A = 1 := by
  unfold subgroupDef_56
  have a : (B.relIndex A : ℚ) ≠ 0 := by exact_mod_cast h.1
  have b : (A.relIndex B : ℚ) ≠ 0 := by exact_mod_cast h.2
  field_simp

theorem lt_of_subgroup_lem {A B : Subgroup Z} (h : subgroupDef_20 A B) : 0 < subgroupDef_56 A B := by
  unfold subgroupDef_56
  have a : (0 : ℚ) < B.relIndex A := by exact_mod_cast Nat.pos_of_ne_zero h.1
  have b : (0 : ℚ) < A.relIndex B := by exact_mod_cast Nat.pos_of_ne_zero h.2
  positivity

theorem eq_of_subgroup_lem_42 (f : Z →* Z) (hf : Function.Injective f) (A B : Subgroup Z) :
    subgroupDef_56 (A.map f) (B.map f) = subgroupDef_56 A B := by
  unfold subgroupDef_56
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]

theorem of_subgroup_lem_11 (f : Z →* Z) (hf : Function.Injective f) {A B : Subgroup Z} (h : subgroupDef_20 A B) :
    subgroupDef_20 (A.map f) (B.map f) := by
  unfold subgroupDef_20
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf, Subgroup.relIndex_map_map_of_injective _ _ hf]
  exact h

abbrev auxDef_1868 (z : Z) : Z →* Z := (MulAut.conj z).toMonoidHom

theorem aux_injective_lem_298 (z : Z) : Function.Injective (auxDef_1868 z) := (MulAut.conj z).injective

theorem aux_eq_lem_6767 (a b : Z) : (auxDef_1868 b).comp (auxDef_1868 a) = auxDef_1868 (b * a) := by
  ext x
  simp [MulAut.conj_apply, mul_assoc]

theorem eq_of_subgroup_lem_25 (K : Subgroup Z) (a b : Z) : (K.map (auxDef_1868 a)).map (auxDef_1868 b) = K.map (auxDef_1868 (b * a)) := by
  rw [Subgroup.map_map, aux_eq_lem_6767]

theorem eq_of_subgroup_lem_36 (K : Subgroup Z) : K.map (auxDef_1868 1) = K := by
  have : auxDef_1868 (1 : Z) = MonoidHom.id Z := by
    ext x
    simp [MulAut.conj_apply]
  rw [this, Subgroup.map_id]

end h_step_31894

theorem aux_lem_26206 : subgroupDef_28 := by
  intro Z _ K S t w hw hK h_step_46499 hSK
  intro K₂
  have h_step_51703 : ∀ z : Z, subgroupDef_20 K (K.map (auxDef_1868 z)) := by
    intro z
    refine ⟨?_, hK z⟩
    have h := Subgroup.relIndex_map_map_of_injective K (K.map (auxDef_1868 z⁻¹)) (aux_injective_lem_298 z)
    rw [ eq_of_subgroup_lem_25, mul_inv_cancel, eq_of_subgroup_lem_36] at h
    rw [h]
    exact hK z⁻¹
  have cm2 : ∀ a b : Z, subgroupDef_20 (K.map (auxDef_1868 a)) (K.map (auxDef_1868 b)) := fun a b =>
    of_subgroup_lem (of_subgroup_lem_14 (h_step_51703 a)) (h_step_51703 b)
  have aux_sym_3010 : subgroupDef_20 K S := ⟨hSK, h_step_46499⟩
  set δ := subgroupDef_56 (K.map (auxDef_1868 t)) K with hδ
  have s1 : subgroupDef_56 (K.map (auxDef_1868 t⁻¹)) K = subgroupDef_56 K (K.map (auxDef_1868 t)) := by
    rw [← eq_of_subgroup_lem_42 (auxDef_1868 t) (aux_injective_lem_298 t), eq_of_subgroup_lem_25, mul_inv_cancel, eq_of_subgroup_lem_36]
  have s1' : δ * subgroupDef_56 (K.map (auxDef_1868 t⁻¹)) K = 1 := by
    rw [s1]; exact eq_of_subgroup_lem_14 (of_subgroup_lem_14 (h_step_51703 t))
  have s2 : subgroupDef_56 (K.map (auxDef_1868 (w * t * w⁻¹))) K = δ := by
    rw [← eq_of_subgroup_lem_42 (auxDef_1868 w⁻¹) (aux_injective_lem_298 w⁻¹), eq_of_subgroup_lem_25,
      show w⁻¹ * (w * t * w⁻¹) = t * w⁻¹ by group]
    have m1 := eq_of_subgroup_lem_19 (cm2 (t * w⁻¹) t) (of_subgroup_lem_14 (h_step_51703 t))
    have aux_sym_1112 := eq_of_subgroup_lem_19 (of_subgroup_lem_14 (h_step_51703 (t * w⁻¹))) (h_step_51703 w⁻¹)
    rw [← aux_sym_1112, ← m1]
    have e : subgroupDef_56 (K.map (auxDef_1868 (t * w⁻¹))) (K.map (auxDef_1868 t)) = subgroupDef_56 (K.map (auxDef_1868 w⁻¹)) K := by
      rw [← eq_of_subgroup_lem_42 (auxDef_1868 t) (aux_injective_lem_298 t) (K.map (auxDef_1868 w⁻¹)) K, eq_of_subgroup_lem_25]
    rw [e, mul_comm (subgroupDef_56 _ K) δ, mul_assoc, eq_of_subgroup_lem_14 (of_subgroup_lem_14 (h_step_51703 w⁻¹)), mul_one]
  rw [hw] at s2
  rw [s2] at s1'
  have aux_sym_4551 : 0 < δ := lt_of_subgroup_lem (of_subgroup_lem_14 (h_step_51703 t))
  have d1 : δ = 1 := by nlinarith
  have h_step_20260 : subgroupDef_20 K₂ S := of_subgroup_lem (of_subgroup_lem_14 (h_step_51703 t)) aux_sym_3010
  refine ⟨h_step_20260.1, ?_⟩
  have key : subgroupDef_56 K₂ S = subgroupDef_56 K S := by
    rw [← eq_of_subgroup_lem_19 (of_subgroup_lem_14 (h_step_51703 t)) aux_sym_3010]
    show δ * _ = _
    rw [d1, one_mul]
  unfold subgroupDef_56 at key
  have a : (K₂.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_step_20260.2
  have b : (K.relIndex S : ℚ) ≠ 0 := by exact_mod_cast h_step_46499
  rw [div_eq_div_iff a b] at key
  exact_mod_cast key

end aux_sym_6671.aux_sym_6929
