import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private theorem aux_sym_2502 (i : Fin d) : gen i * gen i = (1 : aux_sym_348 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = (gen i : aux_sym_348 d) :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private theorem aux_lem_4608 (a : Fin d) (l : List (Fin d)) : aux_sym_133 (a :: l) = gen a * aux_sym_133 l := by
  simp [aux_sym_133]

private def listDef_65 (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem eq_of_list_lem_125 (a : Fin d) {l : List (Fin d)} (hl : aux_sym_22 l) :
    listDef_65 a (listDef_65 a l) = l := by
  match l, hl with
  | [], _ => simp [listDef_65]
  | b :: [], _ => by_cases h : b = a <;> simp [listDef_65, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [listDef_65, Ne.symm hbc]
    · simp [listDef_65, h]

private theorem of_list_lem_42 (a : Fin d) {l : List (Fin d)} (hl : aux_sym_22 l) : aux_sym_22 (listDef_65 a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [listDef_65]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem eq_of_list_lem_121 (a : Fin d) (l : List (Fin d)) : aux_sym_133 (listDef_65 a l) = gen a * aux_sym_133 l := by
  match l with
  | [] => simp [listDef_65, aux_sym_133]
  | b :: l =>
    simp only [listDef_65]
    split_ifs with h
    · subst h
      rw [aux_lem_4608, ← mul_assoc, aux_sym_2502, one_mul]
    · rw [aux_lem_4608]

private def auxDef_12909 (a : Fin d) : Equiv.Perm {l : List (Fin d) // aux_sym_22 l} where
  toFun l := ⟨listDef_65 a l.1, of_list_lem_42 a l.2⟩
  invFun l := ⟨listDef_65 a l.1, of_list_lem_42 a l.2⟩
  left_inv l := Subtype.ext (eq_of_list_lem_125 a l.2)
  right_inv l := Subtype.ext (eq_of_list_lem_125 a l.2)

private def auxDef_8682 : aux_sym_348 d →* Equiv.Perm {l : List (Fin d) // aux_sym_22 l} :=
  PresentedGroup.toGroup (f := auxDef_12909) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [auxDef_12909, eq_of_list_lem_125 i l.2])

private theorem aux_eq_lem_14385 (a : Fin d) (l : {l : List (Fin d) // aux_sym_22 l}) :
    (auxDef_8682 (gen a) l).1 = listDef_65 a l.1 := by
  simp [auxDef_8682, gen, auxDef_12909]

private theorem list_lem_2 {l : List (Fin d)} (hl : aux_sym_22 l) :
    (auxDef_8682 (aux_sym_133 l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons a l ih =>
    have hl' : aux_sym_22 l := (List.isChain_cons.1 hl).2
    rw [aux_lem_4608, map_mul, Equiv.Perm.mul_apply, aux_eq_lem_14385, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [listDef_65, Ne.symm hab]

private theorem list_eq_lem_46 (g : aux_sym_348 d) : aux_sym_133 (auxDef_8682 g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [aux_sym_133]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [aux_eq_lem_14385 i, eq_of_list_lem_121, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [aux_eq_lem_7166 i, map_mul, Equiv.Perm.mul_apply, aux_eq_lem_14385 i, eq_of_list_lem_121, ih]

theorem aux_lem_5253 : AuxNs40 := by
  intro d g
  refine ⟨(auxDef_8682 g ⟨[], List.isChain_nil⟩).1, ⟨(auxDef_8682 g _).2, list_eq_lem_46 g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (list_lem_2 hl).symm

end aux_sym_5167.aux_sym_7962.Order
