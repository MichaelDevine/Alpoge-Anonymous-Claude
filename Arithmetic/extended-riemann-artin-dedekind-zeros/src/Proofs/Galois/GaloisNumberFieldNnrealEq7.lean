module

public import Proofs.Galois.GaloisNumberFieldDistEqZero2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.GaloisNumberFieldNs4
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_eq_lem_15102 {u u' x t : h.W.M.F} (hu : AuxNs305.AuxNs6591 h u) (hu' : AuxNs305.AuxNs6591 h u') (h_step_19063 : aux_sym_6440.aux_sym_9799 u u')
    (hx : aux_sym_6440.AuxNs5301 u u' x) (ht : aux_sym_6440.AuxNs5301 u u' t) (e : aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 t) = aux_sym_6129 x t) :
    aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 (t ⊞₂ u)) = aux_sym_6129 x (t ⊞₂ u) := by
  obtain ⟨kt, -, aux_sym_638⟩ := aux_eq_lem_16120 S hu hu' h_step_19063 ht
  obtain ⟨aux_sym_4128, aux_sym_9982, -⟩ := aux_eq_lem_16120 S hu hu' h_step_19063 hx
  rw [aux_sym_638, (aux_lem_13213 S hu hu' h_step_19063).aux_lem_27896 kt aux_sym_4128, h_step_19063.aux_lem_27896 ht hx, e, aux_sym_9982]

theorem list_mem_lem_8 {n n' : h.W.M.F} (h_step_19063 : aux_sym_6440.aux_sym_9799 n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, aux_sym_6440.AuxNs5301 n n' (u i)) → aux_sym_6440.AuxNs5301 n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => h_step_19063.aux_lem_30355 0
  | a :: l, hl => h_step_19063.aux_lem_29127 (hl a List.mem_cons_self)
      (list_mem_lem_8 h_step_19063 u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem list_ne_lem_3 {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, AuxNs305.AuxNs6591 h (u i) ∧ AuxNs305.AuxNs6591 h (u' i) ∧ aux_sym_6440.aux_sym_9799 (u i) (u' i) ∧
      aux_sym_6440.AuxNs5301 (u i) (u' i) x ∧ ∀ j ∈ l, aux_sym_6440.AuxNs5301 (u i) (u' i) (u j)) →
    aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 ((l.map u).foldr (· ⊞₂ ·) 0)) = aux_sym_6129 x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', h_step_19063, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, aux_sym_4274]
      exact (aux_eq_lem_16120 S hu hu' h_step_19063 hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', h_step_19063, hx, hj⟩ := hl a List.mem_cons_self
      have ht : aux_sym_6440.AuxNs5301 (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        list_mem_lem_8 h_step_19063 u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := list_ne_lem_3 u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, aux_sym_838, aux_sym_2364, fun j hj' => aux_sym_7726 j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, aux_sym_7494 (u a)]
      exact aux_eq_lem_15102 S hu hu' h_step_19063 hx ht ih

theorem eq_of_finset_lem_244 {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, AuxNs305.AuxNs6591 h (u i) ∧ AuxNs305.AuxNs6591 h (u' i) ∧ aux_sym_6440.aux_sym_9799 (u i) (u' i) ∧ aux_sym_6440.AuxNs5301 (u i) (u' i) x ∧
      ∀ j ∈ s, aux_sym_6440.AuxNs5301 (u i) (u' i) (u j)) :
    aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 (aux_sym_4518 s u)) = aux_sym_6129 x (aux_sym_4518 s u) := by
  unfold aux_sym_4518
  refine list_ne_lem_3 S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, aux_sym_838, aux_sym_2364, fun j hj => aux_sym_7726 j (Finset.mem_toList.1 hj)⟩

end aux_sym_10207.AuxNs2966.GaloisNumberFieldNs4

end
