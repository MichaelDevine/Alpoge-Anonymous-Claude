import Proofs.General.AuxLemmas866

open Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.SubgroupListNs
open aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.Order

private theorem aux_lem_13590 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.aux_sym_348 d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.aux_sym_348 d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem eq_of_list_lem_117 {d : ℕ} (l l' : List (Fin d)) : aux_sym_133 (l ++ l') = aux_sym_133 l * aux_sym_133 l' := by
  simp [aux_sym_133]

private theorem eq_of_list_lem_81 {d : ℕ} (l : List (Fin d)) : aux_sym_133 l.reverse = (aux_sym_133 l)⁻¹ := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons a l ih =>
    rw [List.reverse_cons, eq_of_list_lem_117, ih]
    have h : aux_sym_133 [a] = gen a := by simp [aux_sym_133]
    have h' : aux_sym_133 (a :: l) = gen a * aux_sym_133 l := by simp [aux_sym_133]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (aux_lem_13590 a)]

private theorem list_ne_lem_2 {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → aux_sym_22 l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn aux_sym_8036 hr hp
    obtain ⟨b, aux_sym_5108, rfl⟩ := List.exists_cons_of_ne_nil aux_sym_8036
    rcases List.eq_nil_or_concat aux_sym_5108 with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [aux_sym_22])
    · have hrk : aux_sym_22 (e :: k) := by
        unfold aux_sym_22 at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem aux_ne_lem_168 (hN : AuxNs40) (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.aux_sym_348 (d + 2))
    (h_step_25383 : aux_sym_310 ε v g = g) (h_step_29316 : auxDef_106 ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.aux_sym_348 (d + 2)),
      auxDef_106 ε z (g * h) = auxDef_106 ε (auxDef_106 ε z g) h ∧ aux_sym_310 ε z (g * h) = aux_sym_310 ε z g * aux_sym_310 ε (auxDef_106 ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have h_step_28251 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold aux_sym_22 at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [eq_of_list_lem_81, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have aux_sym_8036 : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [aux_sym_133])
  obtain ⟨u, a, hu⟩ := list_ne_lem_2 l.length l rfl aux_sym_8036 hr h_step_28251
  have hg' : g = aux_sym_133 u * gen a * (aux_sym_133 u)⁻¹ := by
    rw [← hw, hu, eq_of_list_lem_117, ← eq_of_list_lem_81]
    simp [aux_sym_133, mul_assoc]
  set h := aux_sym_133 u
  set w := auxDef_106 ε v h
  have hinj : ∀ z z', auxDef_106 ε z h⁻¹ = auxDef_106 ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : auxDef_106 ε (auxDef_106 ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : auxDef_106 ε (auxDef_106 ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have aux_sym_1538 : auxDef_106 ε v g = auxDef_106 ε (aux_sym_159 (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have aux_sym_5488 : auxDef_106 ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : aux_sym_159 (ε a) w = w := hinj _ _ (by rw [← aux_sym_1538, h_step_29316, aux_sym_5488])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [aux_sym_159, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have h_step_54001 : aux_sym_310 ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← h_step_25383, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, h_step_54001, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.SubgroupListNs
