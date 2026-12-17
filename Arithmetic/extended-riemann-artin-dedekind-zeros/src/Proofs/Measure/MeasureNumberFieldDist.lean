module

public import Proofs.Measure.MeasureGaloisNumberField204

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs17
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

def aux_decl_365 (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  aux_sym_4518 s fun j => if j ∈ A then u j else 0

theorem eq_of_list_lem_52 (l : List σ) (v : σ → X) (z : X) (aux_sym_6589 : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [aux_sym_6589 a List.mem_cons_self, ih fun j hj => aux_sym_6589 j (List.mem_cons_of_mem a hj), aux_sym_3680]

theorem eq_of_finset_lem_412 (s : Finset σ) (u : σ → X) (n : ℕ) :
    aux_decl_365 s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold aux_decl_365 aux_sym_4518
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, eq_of_list_lem_52]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem of_finset_lem_376 (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (aux_sym_5024 : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] (u : σ → Y),
        aux_decl_365 s u (insert k A) = u k ⊞₂ aux_decl_365 s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have h_step_320 : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at h_step_320
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 h_step_320).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have aux_sym_1427 : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have h_step_35346 : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [h_step_35346]
      refine aux_sym_5024 _ _ hsub aux_sym_1427 hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← h_step_35346, eq_of_finset_lem_412, eq_of_finset_lem_412, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem aux_lem_27471 (s : Finset σ) (u : σ → X) : aux_decl_365 s u ∅ = 0 := by
  unfold aux_decl_365 aux_sym_4518
  exact eq_of_list_lem_52 _ _ _ fun j _ => by simp

theorem eq_of_finset_lem_56 (s : Finset σ) (u : σ → X) : aux_decl_365 s u s = aux_sym_4518 s u := by
  unfold aux_decl_365
  exact aux_eq_lem_11186 fun i hi => by simp [hi]

theorem sum_le_of_finset_lem_24 (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, aux_sym_6129 z (u j) ≤ aux_sym_6129 z (aux_sym_4518 s u) := by
  rw [← eq_of_finset_lem_56 s u]
  refine of_finset_lem_376 s (fun A => ∑ j ∈ A, aux_sym_6129 z (u j) ≤ aux_sym_6129 z (aux_decl_365 s u A)) ?_ ?_
  · simp [aux_lem_27471]
  · intro A k _ _ h_step_54914 aux_sym_8526 hQ
    show ∑ j ∈ insert k A, aux_sym_6129 z (u j) ≤ aux_sym_6129 z (aux_decl_365 s u (insert k A))
    rw [Finset.sum_insert h_step_54914, aux_sym_8526 X u]
    linarith [aux_lem_27896 z (u k) (aux_decl_365 s u A)]

theorem dist_sum_le_of_finset_lem_10 (s : Finset σ) (u v : σ → X) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← eq_of_finset_lem_56 s u, ← eq_of_finset_lem_56 s v]
  refine of_finset_lem_376 s (fun A => dist (aux_decl_365 s u A) (aux_decl_365 s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [aux_lem_27471]
  · intro A k _ _ h_step_54914 aux_sym_8526 hQ
    show dist (aux_decl_365 s u (insert k A)) (aux_decl_365 s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert h_step_54914, aux_sym_8526 X u, aux_sym_8526 X v]
    linarith [dist_lem_19 (u k) (aux_decl_365 s u A) (v k) (aux_decl_365 s v A)]

end aux_sym_10207.AuxNs3964.AuxNs17

end
