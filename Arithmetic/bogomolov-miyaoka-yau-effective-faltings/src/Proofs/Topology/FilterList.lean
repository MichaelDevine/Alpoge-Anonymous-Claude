import Proofs.General.AuxLemmas772

noncomputable section

open Filter Equiv

namespace aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private abbrev listDef_80 (d j : ℕ) : Type := {l : List (Fin d) // aux_sym_22 l ∧ l.length ≤ j}

private lemma aux_lem_20339 (d j : ℕ) : Finite (listDef_80 d j) :=
  Set.Finite.to_subtype (s := {l : List (Fin d) | aux_sym_22 l ∧ l.length ≤ j})
    ((List.finite_length_le (Fin d) j).subset fun _ hl => hl.2)

private def listDef_65 (j : ℕ) (i : Fin d) (l : List (Fin d)) : List (Fin d) :=
  if l.head? = some i then l.tail else if l.length < j then i :: l else l

private lemma le_of_list_lem_19 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : aux_sym_22 l ∧ l.length ≤ j) :
    aux_sym_22 (listDef_65 j i l) ∧ (listDef_65 j i l).length ≤ j := by
  unfold listDef_65
  split_ifs with h1 h2
  · exact ⟨h.1.tail, by simp; omega⟩
  · refine ⟨List.isChain_cons.2 ⟨?_, h.1⟩, by simp; omega⟩
    intro y hy h_step_14855
    subst h_step_14855
    exact h1 hy
  · exact h

private lemma eq_of_list_lem_125 {j : ℕ} (i : Fin d) {l : List (Fin d)} (h : aux_sym_22 l ∧ l.length ≤ j) :
    listDef_65 j i (listDef_65 j i l) = l := by
  rcases l with _ | ⟨a, l⟩
  · by_cases hj : 0 < j <;> simp [listDef_65, hj]
  · by_cases ha : a = i
    · subst ha
      have hl : l.head? ≠ some a := by
        intro hl
        exact (List.isChain_cons.1 h.1).1 a hl rfl
      have hlen := h.2
      simp only [List.length_cons] at hlen
      simp [listDef_65, hl, show l.length < j by omega]
    · by_cases hj : l.length + 1 < j <;> simp [listDef_65, ha, hj]

private def auxDef_12909 (j : ℕ) (i : Fin d) : Perm (listDef_80 d j) :=
  Function.Involutive.toPerm (fun l => ⟨listDef_65 j i l.1, le_of_list_lem_19 i l.2⟩)
    fun l => Subtype.ext (eq_of_list_lem_125 i l.2)

private def auxDef_8682 (d j : ℕ) : aux_sym_348 d →* Perm (listDef_80 d j) :=
  PresentedGroup.toGroup (f := auxDef_12909 j) (by
    rintro _ ⟨i, rfl⟩
    ext l : 1
    simp [auxDef_12909]
    exact Subtype.ext (eq_of_list_lem_125 i l.2))

private lemma aux_eq_lem_14385 (j : ℕ) (i : Fin d) : auxDef_8682 d j (gen i) = auxDef_12909 j i :=
  PresentedGroup.toGroup.of _

private lemma aux_lem_4608 (a : Fin d) (w : List (Fin d)) : aux_sym_133 (a :: w) = gen a * aux_sym_133 w := by
  simp [aux_sym_133]

private def auxDef_791 (d j : ℕ) : listDef_80 d j := ⟨[], by simp [aux_sym_22], by simp⟩

private lemma list_lem_2 {j : ℕ} :
    ∀ w : List (Fin d), aux_sym_22 w → w.length ≤ j → (auxDef_8682 d j (aux_sym_133 w) (auxDef_791 d j)).1 = w
  | [], _, _ => by simp [aux_sym_133, auxDef_791]
  | a :: w, hw, hj => by
    have hlen : w.length < j := by simp only [List.length_cons] at hj; omega
    have ih := list_lem_2 w hw.tail hlen.le
    rw [aux_lem_4608, map_mul, Perm.mul_apply, aux_eq_lem_14385]
    have hhead : w.head? ≠ some a := fun hl => (List.isChain_cons.1 hw).1 a hl rfl
    simp only [auxDef_12909, Function.Involutive.coe_toPerm, listDef_65, ih]
    simp [hhead, hlen]

private lemma aux_lem_27889 (L : Type) [Finite L] : Finite (aux_sym_348 d →* Perm L) :=
  Finite.of_injective (fun f i => f (gen i)) fun _ _ h => PresentedGroup.ext fun i => congrFun h i

private def auxDef_5718 (L : Type) : MulAut (aux_sym_348 d) →* Perm (aux_sym_348 d →* Perm L) where
  toFun φ :=
    { toFun := fun f => f.comp φ.symm.toMonoidHom
      invFun := fun f => f.comp φ.toMonoidHom
      left_inv := fun f => MonoidHom.ext fun g => by simp
      right_inv := fun f => MonoidHom.ext fun g => by simp }
  map_one' := Equiv.ext fun f => MonoidHom.ext fun g => rfl
  map_mul' _ _ := Equiv.ext fun f => MonoidHom.ext fun g => rfl

theorem aux_lem_7929 : auxDef_13839 := by
  intro aux_sym_6672 d
  refine ⟨fun j => (auxDef_5718 (d := d) (listDef_80 d j)).ker, fun j => ?_, ?_⟩
  · have := aux_lem_20339 d j
    have := aux_lem_27889 (d := d) (listDef_80 d j)
    exact ⟨inferInstance, inferInstance⟩
  intro φ hφ
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ g := by
    by_contra! h
    exact hφ (MulEquiv.ext h)
  obtain ⟨w, ⟨hw, h_step_17737⟩, -⟩ := aux_sym_6672 d (g⁻¹ * φ g)
  have aux_sym_8036 : w ≠ [] := by
    rintro rfl
    rw [aux_sym_133, List.map_nil, List.prod_nil] at h_step_17737
    exact hg (inv_mul_eq_one.1 h_step_17737.symm).symm
  refine eventually_atTop.2 ⟨w.length, fun j hj hmem => aux_sym_8036 ?_⟩
  have hfix : (auxDef_8682 d j).comp φ.symm.toMonoidHom = auxDef_8682 d j :=
    congrArg (· (auxDef_8682 d j)) (MonoidHom.mem_ker.1 hmem)
  have hφg : auxDef_8682 d j (φ g) = auxDef_8682 d j g := by
    simpa using (DFunLike.congr_fun hfix (φ g)).symm
  have h := list_lem_2 w hw hj
  rw [h_step_17737, map_mul, hφg, map_inv, inv_mul_cancel, Perm.one_apply] at h
  exact h.symm

end aux_sym_5167.aux_sym_7962.Order
