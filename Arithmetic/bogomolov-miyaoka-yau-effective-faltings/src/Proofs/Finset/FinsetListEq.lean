import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102.FinsetListNs2
open aux_sym_5167.aux_sym_7962.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma aux_sym_2502 (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma aux_lem_4608 (x : Fin d) (l : List (Fin d)) : aux_sym_133 (x :: l) = gen x * aux_sym_133 l := by
  simp [aux_sym_133]

lemma eq_of_list_lem_117 (l m : List (Fin d)) : aux_sym_133 (l ++ m) = aux_sym_133 l * aux_sym_133 m := by
  simp [aux_sym_133]

lemma aux_eq_lem_12661 (hN : AuxNs40) (g : aux_sym_348 d) : aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma eq_of_list_lem_36 (hN : AuxNs40) {g : aux_sym_348 d} {l : List (Fin d)} (hl : aux_sym_22 l) (h : aux_sym_133 l = g) :
    aux_sym_1319 g = l :=
  (hN d g).unique (aux_eq_lem_12661 hN g) ⟨hl, h⟩

lemma aux_eq_lem_7467 (hN : AuxNs40) : aux_sym_1319 (1 : aux_sym_348 d) = [] :=
  eq_of_list_lem_36 hN List.isChain_nil (by simp [aux_sym_133])

lemma eq_of_list_lem_6 (hN : AuxNs40) {l : List (Fin d)} (hl : aux_sym_22 l) (h : aux_sym_133 l = 1) :
    l = [] := by
  rw [← eq_of_list_lem_36 hN hl h, aux_eq_lem_7467 hN]

lemma aux_eq_lem_2923 (g : aux_sym_348 d) : aux_decl_501 g = aux_sym_7863 (aux_sym_1319 g) := rfl

lemma eq_of_list_lem_92 (hN : AuxNs40) {l : List (Fin d)} (hl : aux_sym_22 l) : aux_decl_501 (aux_sym_133 l) = aux_sym_7863 l := by
  rw [aux_eq_lem_2923, eq_of_list_lem_36 hN hl rfl]

lemma aux_eq_lem_12424 (e : Sym2 V) (σ : Perm V) : aux_sym_159 (e.map σ) = σ * aux_sym_159 e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [aux_sym_159, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma aux_eq_lem_236 (e : Sym2 V) (v : V) : aux_sym_159 e (aux_sym_159 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [aux_sym_159, Sym2.lift_mk, swap_apply_self]

lemma aux_eq_lem_7667 {e : Sym2 V} {v : V} (aux_sym_6589 : v ∉ e) : aux_sym_159 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at aux_sym_6589
    simp [aux_sym_159, Sym2.lift_mk, swap_apply_of_ne_of_ne aux_sym_6589.1 aux_sym_6589.2]

section Laws
variable [Fintype V] (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma aux_sym_8793 (v : V) (g h : Order.aux_sym_348 (d + 2)) : auxDef_106 ε v (g * h) = auxDef_106 ε (auxDef_106 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma aux_sym_754 (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε v (g * h) = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma aux_sym_4883 (v : V) : auxDef_106 ε v 1 = v := (hw d V ε v).2.1

lemma aux_sym_2978 (v : V) : aux_sym_310 ε v 1 = 1 := (hw d V ε v).2.2.1

lemma aux_eq_lem_13235 (v : V) (i : Fin (d + 2)) : auxDef_106 ε v (gen i) = aux_sym_159 (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma aux_eq_lem_13453 (v : V) (i : Fin (d + 2)) : aux_sym_310 ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma aux_eq_lem_7855 {v : V} {g : Order.aux_sym_348 (d + 2)} (h : aux_sym_310 ε v g = 1) : auxDef_106 ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, aux_sym_4883 hw]

lemma mem_of_finset_lem_7 {S : Finset (Fin (d + 2))} {v : V} {g : Order.aux_sym_348 (d + 2)} (hg : g ∈ aux_sym_60 S) :
    aux_sym_310 ε v g ∈ aux_sym_60 S ∧ ∀ i ∈ aux_sym_1319 (aux_sym_310 ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (aux_sym_310 ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.aux_sym_348 (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma aux_eq_lem_2576 (hN : AuxNs40) (hw : cardDef_3) (hφ : auxDef_2442 a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (aux_sym_159 (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.aux_sym_348 (d + 2)) : auxDef_106 ε' v (φ g) = auxDef_106 ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), auxDef_106 ε' v (φ (gen i)) = aux_sym_159 (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, aux_eq_lem_13235 hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, aux_sym_8793 hw, aux_sym_8793 hw, aux_eq_lem_13235 hw, aux_eq_lem_13235 hw, aux_eq_lem_13235 hw, hb, ha, aux_eq_lem_12424]
      simp [Perm.mul_apply, aux_eq_lem_236]
    rw [(hφ.2.2.2 i hia hib), aux_eq_lem_13235 hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), auxDef_106 ε' v (φ (aux_sym_133 l)) = auxDef_106 ε v (aux_sym_133 l) := by
    intro l
    induction l with
    | nil => intro v; simp [aux_sym_133, aux_sym_4883 hw]
    | cons i l ih =>
      intro v
      rw [aux_lem_4608, map_mul, aux_sym_8793 hw, aux_sym_8793 hw, hgen, aux_eq_lem_13235 hw, ih]
  rw [← (aux_eq_lem_12661 hN g).2]
  exact key _ v

end Swap

end aux_sym_5167.aux_sym_7962.AuxNs102.FinsetListNs2
