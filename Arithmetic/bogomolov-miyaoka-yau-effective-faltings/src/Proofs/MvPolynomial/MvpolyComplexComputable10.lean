import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs1537
open aux_sym_5167.aux_sym_7037 MvPolynomial AuxNs5782 Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem of_complex_lem_506 {b b' : ℕ} {R : (V → ℂ) → Prop} (h : AuxNs680 b R) (le : b ≤ b') : AuxNs680 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem of_complex_lem_293 {b : ℕ} {R S : (V → ℂ) → Prop} (h : AuxNs680 b R) (e : ∀ y, S y ↔ R y) : AuxNs680 b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem of_complex_lem_199 (L : MvpolyComplexCardStruct G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : AuxNs680 b R) (h' : AuxNs680 b S) :
    AuxNs680 (G (b + 2)) fun y => R y ∧ S y := by
  refine of_complex_lem_293 (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact of_complex_lem_506 h' (Nat.le_add_right _ _)
    · exact of_complex_lem_506 h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem mvpoly_complex_eq_lem_3 (L : MvpolyComplexCardStruct G) (u w : V) :
    AuxNs680 (G (aux_sym_5460 (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  of_complex_lem_293 ((L.zero Bool (X true - X false) _ le_rfl).aux_sym_9758 fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def aux_sym_23 {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def complexOptionDef_18 {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem eq_of_complex_option_lem_6 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (aux_sym_23 n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold aux_sym_23
  rw [dif_pos hi]
  cases aux_sym_6589 : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j aux_sym_6589

theorem of_complex_option_lem_8 (L : MvpolyComplexCardStruct G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, AuxNs680 b (T j)) (hb : G 0 ≤ b) (i : Fin n) : AuxNs680 b (complexOptionDef_18 v T i) := by
  show AuxNs680 b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact of_complex_lem_506 (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact of_complex_lem_506 (L.pure _ True 0) hb
    | inr j => exact (hT j).aux_sym_9758 (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem iff_of_complex_option_lem_3 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (aux_sym_6589 : v i = some (.inr j)) :
    complexOptionDef_18 v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold complexOptionDef_18
  rw [aux_sym_6589]
  exact Iff.of_eq (congrArg (T j) e)

theorem of_complex_option_lem_2 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    complexOptionDef_18 v T i (Sum.elim y u) := by
  cases aux_sym_6589 : v i with
  | none => simp [complexOptionDef_18, aux_sym_6589]
  | some s =>
    cases s with
    | inl k => simp [complexOptionDef_18, aux_sym_6589]
    | inr j => exact (iff_of_complex_option_lem_3 aux_sym_6589).2 (h j aux_sym_6589)

end aux_sym_5167.aux_sym_7037.AuxNs1537
