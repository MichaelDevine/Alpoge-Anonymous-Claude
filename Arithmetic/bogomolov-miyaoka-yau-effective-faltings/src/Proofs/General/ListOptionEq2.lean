import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private lemma aux_sym_2502 (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (aux_sym_2502 i)

private lemma eq_of_list_lem_117 (u v : List (Fin d)) : aux_sym_133 (u ++ v) = aux_sym_133 u * aux_sym_133 v := by
  simp [aux_sym_133, List.map_append, List.prod_append]

private lemma eq_of_list_lem_81 (l : List (Fin d)) : aux_sym_133 l.reverse = (aux_sym_133 l)⁻¹ := by
  rw [aux_sym_133, aux_sym_133, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, aux_eq_lem_7166]

private lemma eq_of_option_lem_84 (x y : Option (Fin d)) : aux_sym_302 y x = -aux_sym_302 x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [aux_sym_302, ← Int.sign_neg]

private lemma eq_of_list_lem_105 (a : Fin d) (l : List (Fin d)) :
    aux_sym_7863 (a :: l) = aux_sym_302 (some a) l.head? + aux_sym_7863 l := by
  cases l with
  | nil => simp [aux_sym_7863, aux_sym_302]
  | cons b t => simp [aux_sym_7863]

private lemma eq_of_list_lem_119 (u v : List (Fin d)) :
    aux_sym_7863 (u ++ v) = aux_sym_7863 u + aux_sym_302 u.getLast? v.head? + aux_sym_7863 v := by
  induction u with
  | nil => simp [aux_sym_7863, aux_sym_302]
  | cons a t ih =>
    rw [List.cons_append, eq_of_list_lem_105, ih, eq_of_list_lem_105 a t]
    cases t with
    | nil => simp [aux_sym_7863, aux_sym_302]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma eq_of_list_lem_12 (l : List (Fin d)) : aux_sym_7863 l.reverse = -aux_sym_7863 l := by
  induction l with
  | nil => simp [aux_sym_7863]
  | cons a t ih =>
    rw [List.reverse_cons, eq_of_list_lem_119, ih, List.getLast?_reverse, eq_of_list_lem_105 a t,
      List.head?_cons, eq_of_option_lem_84 (some a) t.head?, show aux_sym_7863 [a] = 0 from rfl]
    ring

private lemma of_list_lem_59 {l : List (Fin d)} (h : aux_sym_22 l) : aux_sym_22 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma eq_of_list_lem_92 (hN : AuxNs40) {l : List (Fin d)} (hl : aux_sym_22 l) :
    aux_decl_501 (aux_sym_133 l) = aux_sym_7863 l := by
  have hs := Classical.epsilon_spec (p := fun l' => aux_sym_22 l' ∧ aux_sym_133 l' = aux_sym_133 l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (aux_sym_133 l)
  unfold aux_decl_501
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma aux_lem_17129 (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem AuxNs2608 : auxDef_8649 := by
  intro hN d
  refine ⟨fun l hl => eq_of_list_lem_92 hN hl, eq_of_list_lem_119, ?_, aux_lem_17129, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← eq_of_list_lem_81, eq_of_list_lem_92 hN (of_list_lem_59 hl), eq_of_list_lem_92 hN hl, eq_of_list_lem_12]
  · intro u v w huv huw hvw
    have aux_sym_6589 : aux_sym_22 v := (List.isChain_append.1 huv).2.1
    have hw : aux_sym_22 w := (List.isChain_append.1 huw).2.1
    have hvw' : aux_sym_22 (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨of_list_lem_59 aux_sym_6589, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have aux_sym_8200 : (aux_sym_133 (u ++ v))⁻¹ * aux_sym_133 (u ++ w) = aux_sym_133 (v.reverse ++ w) := by
      rw [eq_of_list_lem_117, eq_of_list_lem_117, eq_of_list_lem_117, eq_of_list_lem_81]
      group
    unfold aux_decl_989
    rw [aux_sym_8200, eq_of_list_lem_92 hN huv, eq_of_list_lem_92 hN huw, eq_of_list_lem_92 hN hvw', eq_of_list_lem_119, eq_of_list_lem_119,
      eq_of_list_lem_119, eq_of_list_lem_12, List.getLast?_reverse]
    ring

end aux_sym_5167.aux_sym_7962.Order
