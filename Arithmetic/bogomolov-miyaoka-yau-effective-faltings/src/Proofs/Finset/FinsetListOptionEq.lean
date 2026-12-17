import Proofs.General.AuxLemmas866
import Proofs.General.SubgroupEq
import Proofs.General.ListOptionEq

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma aux_sym_2502 (i : Fin d) : gen i * gen i = (1 : Order.aux_sym_348 d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = (gen i : Order.aux_sym_348 d) :=
  inv_eq_of_mul_eq_one_left (aux_sym_2502 i)

private lemma eq_of_list_lem_81 (l : List (Fin d)) : aux_sym_133 l.reverse = (aux_sym_133 l)⁻¹ := by
  rw [aux_sym_133, aux_sym_133, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, aux_eq_lem_7166]

private lemma of_list_lem_59 {l : List (Fin d)} (h : aux_sym_22 l) : aux_sym_22 l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma aux_eq_lem_12661 (hN : AuxNs40) (g : Order.aux_sym_348 d) : aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g :=
  Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = g) (hN d g).exists

private lemma eq_of_list_lem_36 (hN : AuxNs40) {l : List (Fin d)} (hl : aux_sym_22 l) {g : Order.aux_sym_348 d}
    (h : aux_sym_133 l = g) : aux_sym_1319 g = l :=
  (hN d g).unique (aux_eq_lem_12661 hN g) ⟨hl, h⟩

private lemma aux_eq_lem_4735 (hN : AuxNs40) (g : Order.aux_sym_348 d) : aux_sym_1319 g⁻¹ = (aux_sym_1319 g).reverse :=
  eq_of_list_lem_36 hN (of_list_lem_59 (aux_eq_lem_12661 hN g).1) (by rw [eq_of_list_lem_81, (aux_eq_lem_12661 hN g).2])

private lemma le_of_list_lem_2 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (aux_sym_7360 ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    rw [aux_sym_7360]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma mem_of_list_lem_11 (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (aux_sym_7360 ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra aux_sym_6589
  have hl := le_of_list_lem_2 ε v l
  rw [aux_sym_7360, ite_eq_right aux_sym_6589] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem eq_of_finset_lem_126 (hN : AuxNs40) (hW : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.aux_sym_348 (d + 2)) (hg : g ∈ aux_sym_60 S) :
    (∀ i, (aux_sym_1319 (aux_sym_310 ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (aux_sym_1319 (aux_sym_310 ε v g)).getLast? = some i → auxDef_106 ε v g ∈ ε i) ∧ ∀ i ∈ aux_sym_1319 (aux_sym_310 ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.aux_sym_348 (d + 2)) i, (aux_sym_1319 (aux_sym_310 ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : aux_sym_1319 (aux_sym_310 ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact mem_of_list_lem_11 ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : aux_sym_310 ε (auxDef_106 ε v g) g⁻¹ = (aux_sym_310 ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (auxDef_106 ε v g) g⁻¹ i
    rw [hinv, aux_eq_lem_4735 hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (aux_sym_310 ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem aux_lem_17528 : auxDef_12431 := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨h_step_29316, h_step_25383⟩ := AuxNs3344.AuxNs1540.SubgroupNs.aux_eq_lem_13052 hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨h_step_29316, ?_⟩
  rw [h_step_25383]
  obtain ⟨hhead, hlast, h_step_55390⟩ := eq_of_finset_lem_126 hN hW ε {a, b} v g hg
  have h_step_42588 : ∀ i ∈ aux_sym_1319 (aux_sym_310 ε v g), i = a ∨ i = b := fun i hi => by simpa using h_step_55390 i hi
  obtain ⟨D2, aux_sym_753, D1⟩ := AuxNs3344.AuxNs1540.ListOptionNs.aux_ne_lem_199 hN hB φ hφ (aux_sym_310 ε v g) h_step_42588
  by_cases hx : aux_sym_310 ε v g = 1
  · have hw : auxDef_106 ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [aux_eq_lem_7166, aux_sym_2502]
  have aux_sym_8036 : aux_sym_1319 (aux_sym_310 ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (aux_eq_lem_12661 hN (aux_sym_310 ε v g)).2, h]
    rfl
  have h_step_35130 : v ∉ ε a → (aux_sym_1319 (aux_sym_310 ε v g)).head? = some b := by
    intro hva
    rcases hi : (aux_sym_1319 (aux_sym_310 ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) aux_sym_8036
    · rcases h_step_42588 i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have h_step_26588 : auxDef_106 ε v g ∉ ε a → (aux_sym_1319 (aux_sym_310 ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (aux_sym_1319 (aux_sym_310 ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) aux_sym_8036
    · rcases h_step_42588 i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases aux_sym_6589 : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : auxDef_106 ε v g ∈ ε b ∧ auxDef_106 ε v g ∉ ε a
  · obtain ⟨hw1, aux_sym_5848⟩ := D1 (h_step_35130 aux_sym_6589.2) (h_step_26588 hw.2)
    simp only [ite_eq_left aux_sym_6589, ite_eq_left hw, aux_eq_lem_7166]
    exact ⟨⟨fun h => absurd h aux_sym_5848, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, aux_sym_5848⟩ := D2 (h_step_35130 aux_sym_6589.2)
    simp only [ite_eq_left aux_sym_6589, ite_eq_right hw, aux_eq_lem_7166, mul_one]
    exact ⟨⟨fun h => absurd h aux_sym_5848, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, aux_sym_5848⟩ := aux_sym_753 (h_step_26588 hw.2)
    simp only [ite_eq_right aux_sym_6589, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h aux_sym_5848, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right aux_sym_6589, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end aux_sym_5167.aux_sym_7962.AuxNs102
