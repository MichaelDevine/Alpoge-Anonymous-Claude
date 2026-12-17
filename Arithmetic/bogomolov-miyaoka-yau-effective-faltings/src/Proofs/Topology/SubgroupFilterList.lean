import Proofs.General.AuxLemmas866

noncomputable section

open Filter Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open _root_.aux_sym_5167.aux_sym_7962.Order

section h_step_17816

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

private def auxDef_8682 (d j : ℕ) : Order.aux_sym_348 d →* Perm (listDef_80 d j) :=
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

private lemma aux_eq_lem_15794 (aux_sym_6672 : AuxNs40) {x : Order.aux_sym_348 d}
    (hx : ∀ j, auxDef_8682 d j x = 1) : x = 1 := by
  obtain ⟨w, ⟨hw, rfl⟩, -⟩ := aux_sym_6672 d x
  have h := list_lem_2 w hw le_rfl
  rw [hx, Perm.one_apply] at h
  rw [← h]
  rfl

end h_step_17816

section Cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

private def auxDef_10396 (ε : Fin d → Sym2 V) (L : Type) : Set (V → Order.aux_sym_348 d → Perm L) :=
  {c | (∀ v g h, c v (g * h) = c v g * c (auxDef_106 ε v g) h) ∧ ∀ v g h, aux_sym_310 ε v g = aux_sym_310 ε v h → c v g = c v h}

private lemma aux_mem_lem_420 [Fintype V] (carry : auxDef_1842) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {ψ : MulAut (Order.aux_sym_348 (d + 2))} (hψ : aux_sym_9908 ψ ε ε) {c : V → Order.aux_sym_348 (d + 2) → Perm L} (hc : c ∈ auxDef_10396 ε L) :
    (fun v g => c v (ψ g)) ∈ auxDef_10396 ε L := by
  refine ⟨fun v g h => ?_, fun v g h hgh => hc.2 v _ _ ?_⟩
  · dsimp only
    rw [map_mul, hc.1, (hψ.2 v g).1]
  · exact ((((carry d V ε).2.1 ψ ε hψ).2.2 v g).1 h).2 hgh

private lemma aux_eq_lem_1746 [Fintype V] (aux_sym_7177 : cardDef_3) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c : V → Order.aux_sym_348 (d + 2) → Perm L} (hc : c ∈ auxDef_10396 ε L) (v : V) : c v 1 = 1 := by
  have h := hc.1 v 1 1
  rw [mul_one, (aux_sym_7177 d V ε v).2.1] at h
  exact mul_eq_left.1 h.symm

private lemma list_eq_lem_14 [Fintype V] (aux_sym_7177 : cardDef_3) {d : ℕ} {ε : Fin (d + 2) → Sym2 V} {L : Type}
    {c c' : V → Order.aux_sym_348 (d + 2) → Perm L} (hc : c ∈ auxDef_10396 ε L) (hc' : c' ∈ auxDef_10396 ε L)
    (h : ∀ v i, c v (gen i) = c' v (gen i)) : ∀ (l : List (Fin (d + 2))) v, c v (aux_sym_133 l) = c' v (aux_sym_133 l)
  | [], v => by
    rw [show aux_sym_133 ([] : List (Fin (d + 2))) = 1 by simp [aux_sym_133], aux_eq_lem_1746 aux_sym_7177 hc, aux_eq_lem_1746 aux_sym_7177 hc']
  | i :: l, v => by rw [aux_lem_4608, hc.1, hc'.1, h, list_eq_lem_14 aux_sym_7177 hc hc' h l]

private lemma aux_lem_4487 [Fintype V] (aux_sym_6672 : AuxNs40) (aux_sym_7177 : cardDef_3) {d : ℕ}
    (ε : Fin (d + 2) → Sym2 V) (L : Type) [Finite L] : Finite (auxDef_10396 ε L) := by
  refine Finite.of_injective (fun c : auxDef_10396 ε L => fun v i => c.1 v (gen i)) fun c c' h_step_35289 => ?_
  refine Subtype.ext (funext fun v => funext fun g => ?_)
  obtain ⟨l, ⟨-, rfl⟩, -⟩ := aux_sym_6672 (d + 2) g
  exact list_eq_lem_14 aux_sym_7177 c.2 c'.2 (fun v i => congrFun (congrFun h_step_35289 v) i) l v

private def subgroupDef_8 [Fintype V] (carry : auxDef_1842) {d : ℕ} (ε : Fin (d + 2) → Sym2 V)
    (H : Subgroup (MulAut (Order.aux_sym_348 (d + 2)))) (hH : ∀ φ ∈ H, aux_sym_9908 φ ε ε) (L : Type) :
    H →* Perm (auxDef_10396 ε L) where
  toFun φ :=
    { toFun := fun c => ⟨fun v g => c.1 v (φ.1⁻¹ g), aux_mem_lem_420 carry (hH _ (H.inv_mem φ.2)) c.2⟩
      invFun := fun c => ⟨fun v g => c.1 v (φ.1 g), aux_mem_lem_420 carry (hH _ φ.2) c.2⟩
      left_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp)
      right_inv := fun c => Subtype.ext (funext fun v => funext fun g => by simp) }
  map_one' := Equiv.ext fun c => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun c => Subtype.ext rfl

end Cocycle

theorem aux_lem_15325 : auxDef_6903 := by
  intro aux_sym_6672 aux_sym_7177 carry d V _ _ ε H hH
  let K : ℕ → Subgroup H := fun j => (subgroupDef_8 carry ε H hH (listDef_80 (d + 2) j)).ker
  have hK : ∀ j, (K j).Normal ∧ (K j).FiniteIndex := fun j => by
    have := aux_lem_20339 (d + 2) j
    have := aux_lem_4487 aux_sym_6672 aux_sym_7177 ε (listDef_80 (d + 2) j)
    exact ⟨(subgroupDef_8 carry ε H hH (listDef_80 (d + 2) j)).normal_ker,
      inferInstanceAs (subgroupDef_8 carry ε H hH (listDef_80 (d + 2) j)).ker.FiniteIndex⟩
  refine ⟨fun j => ⨅ k : Fin (j + 1), K k, fun j j' hjj' => ?_, fun j => ?_, fun φ => ?_⟩
  · exact le_iInf fun k => iInf_le (fun k : Fin (j' + 1) => K k) ⟨k, by omega⟩
  · exact ⟨Subgroup.normal_iInf_normal fun k => (hK k).1, Subgroup.finiteIndex_iInf fun k => (hK k).2⟩
  constructor
  · intro hfix j
    refine Subgroup.mem_iInf.2 fun k => MonoidHom.mem_ker.2 (Equiv.ext fun c => Subtype.ext ?_)
    funext v g
    refine c.2.2 v _ _ ?_
    simpa [MulAut.apply_inv_self] using (hfix v (φ.1⁻¹ g)).symm
  · intro hmem v g
    have h_step_45800 : ∀ j, (fun v g => auxDef_8682 (d + 2) j (aux_sym_310 ε v g)) ∈ auxDef_10396 ε (listDef_80 (d + 2) j) :=
      fun j => ⟨fun v g h => by dsimp only; rw [(((aux_sym_7177 d V ε v).2.2.2.2 g).1 h).2, map_mul],
        fun v g h hgh => by dsimp only; rw [hgh]⟩
    have key : ∀ j, auxDef_8682 (d + 2) j (aux_sym_310 ε v g) = auxDef_8682 (d + 2) j (aux_sym_310 ε v (φ.1 g)) := by
      intro j
      have hj : φ ∈ K j := Subgroup.mem_iInf.1 (hmem j) ⟨j, Nat.lt_succ_self j⟩
      have := congrArg (fun c : auxDef_10396 ε (listDef_80 (d + 2) j) => c.1 v (φ.1 g))
        (DFunLike.congr_fun (MonoidHom.mem_ker.1 hj) ⟨_, h_step_45800 j⟩)
      simpa [subgroupDef_8, MulAut.inv_apply_self] using this
    have h1 := aux_eq_lem_15794 aux_sym_6672 (x := (aux_sym_310 ε v (φ.1 g))⁻¹ * aux_sym_310 ε v g) fun j => by
      rw [map_mul, map_inv, key, inv_mul_cancel]
    exact inv_mul_eq_one.1 h1

end aux_sym_5167.aux_sym_7962.AuxNs102
