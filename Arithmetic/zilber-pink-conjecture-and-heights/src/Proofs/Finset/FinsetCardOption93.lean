module
public import Proofs.Finset.FinsetCardOptionLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385.aux_sym_9762
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {O P Q G J J' : Type}

abbrev aux_sym_192 [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := aux_sym_864 (fun _ => 1) φ v (some p)

def AuxNs2813 (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma aux_eq_lem_7200 (φ : O → Option P) (v : O → F) (p : P) : aux_sym_192 φ v p = ∑ o, aux_sym_294 (φ o = some p) * v o := by
  simp [aux_sym_192, aux_sym_864]

lemma aux_eq_lem_4527 (h : AuxNs2813 φ) {o : O} (e : φ o = some p) : aux_sym_192 φ v p = v o := by
  rw [aux_eq_lem_7200, sum_eq_single o (fun b _ hb => by rw [aux_sym_7818 (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [aux_eq_lem_2840 e, one_mul]

lemma aux_eq_zero_lem_271 (e : ∀ o, φ o ≠ some p) : aux_sym_192 φ v p = 0 := by
  rw [aux_eq_lem_7200]
  exact sum_eq_zero fun o _ => by rw [aux_sym_7818 (e o), zero_mul]

lemma aux_eq_lem_10883 (e : aux_sym_192 φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((aux_eq_zero_lem_271 fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma eq_of_option_lem_66 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : aux_sym_192 φ v p = aux_sym_192 φ' v q := by
  rw [aux_eq_lem_7200, aux_eq_lem_7200]
  exact sum_congr rfl fun o _ => by rw [aux_eq_lem_4920 (e o)]

lemma eq_of_option_lem_97 [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    aux_sym_192 ψ (aux_sym_192 φ v) q = aux_sym_192 (fun o => (φ o).bind ψ) v q := by
  simp only [aux_eq_lem_7200, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [aux_sym_7818 (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def aux_sym_7063 (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma iff_of_option_lem_3 {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : aux_sym_7063 Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold aux_sym_7063
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma AuxNs2813.aux_sym_7063 {Ψ : O → Option (G × (J ⊕ P))} (h : AuxNs2813 Ψ) : AuxNs2813 (aux_sym_7063 Ψ) := by
  intro a b p ha hb
  rw [iff_of_option_lem_3] at ha hb
  exact h a b _ ha hb

def aux_sym_158 (Ψ : O → Option (G × (J ⊕ P))) (h_step_17131 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (h_step_17131 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {h_step_17131 : G × J → Option (G × Q)} {o : O} {g : G}

lemma aux_iff_lem_1849 {q : Q} : aux_sym_158 Ψ h_step_17131 o = some (g, .inl q) ↔ (aux_sym_7063 Ψ o).bind h_step_17131 = some (g, q) := by
  unfold aux_sym_158 aux_sym_7063
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma aux_iff_lem_419 {j : P} : aux_sym_158 Ψ h_step_17131 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold aux_sym_158
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma AuxNs2813.aux_sym_158 (h : AuxNs2813 Ψ) (h' : AuxNs2813 h_step_17131) : AuxNs2813 (aux_sym_158 Ψ h_step_17131) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [aux_iff_lem_1849, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.aux_sym_7063 a b _ hx hy
  · rw [aux_iff_lem_419] at ha hb
    exact h _ _ _ ha hb

lemma aux_ne_lem_126 (h : Ψ o ≠ none) (h' : ∀ p, aux_sym_7063 Ψ o = some p → h_step_17131 p ≠ none) : aux_sym_158 Ψ h_step_17131 o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, aux_sym_5656⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (iff_of_option_lem_3.mpr e))
    simp [aux_sym_158, e, aux_sym_5656]
  · simp [aux_sym_158, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma aux_eq_lem_9684 (q : Q) : aux_sym_192 (aux_sym_158 Ψ h_step_17131) v (g, .inl q) = aux_sym_192 h_step_17131 (aux_sym_192 (aux_sym_7063 Ψ) v) (g, q) := by
  rw [eq_of_option_lem_97]
  exact eq_of_option_lem_66 fun o => aux_iff_lem_1849
lemma aux_eq_lem_15151 (j : P) : aux_sym_192 (aux_sym_158 Ψ h_step_17131) v (g, .inr j) = aux_sym_192 Ψ v (g, .inr j) := by
  exact eq_of_option_lem_66 fun o => aux_iff_lem_419
lemma aux_eq_lem_15878 (p : G × J) : aux_sym_192 (aux_sym_7063 Ψ) v p = aux_sym_192 Ψ v (p.1, .inl p.2) := by
  exact eq_of_option_lem_66 fun o => iff_of_option_lem_3
end

def aux_sym_7617 {T : ℕ} (d : P → zmodDef T) (φ : zmodDef T → J → Option P) (o : zmodDef T × J) : Option (zmodDef T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → zmodDef T} {φ : zmodDef T → J → Option P}
lemma aux_lem_5666 {o : zmodDef T × J} {p : zmodDef T × P} : aux_sym_7617 d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold aux_sym_7617
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma AuxNs2813.aux_sym_7617 (h : ∀ g, AuxNs2813 (φ g)) : AuxNs2813 (aux_sym_7617 d φ) := by
  intro a b p ha hb
  rw [aux_lem_5666] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma aux_eq_lem_6897 [Fintype J] (v : zmodDef T × J → F) (g : zmodDef T) (p : P) :
    aux_sym_192 (aux_sym_7617 d φ) v (g + d p, p) = aux_sym_192 (φ g) (fun a => v (g, a)) p := by
  rw [aux_eq_lem_7200, aux_eq_lem_7200, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact aux_eq_lem_4920 (by rw [aux_lem_5666]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [aux_sym_7818, zero_mul]
    rw [aux_lem_5666]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end aux_sym_4249.AuxNs385.aux_sym_9762
