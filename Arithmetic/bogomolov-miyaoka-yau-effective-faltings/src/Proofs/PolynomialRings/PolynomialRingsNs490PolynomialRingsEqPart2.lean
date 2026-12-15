import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs490
open Arithmetic2.EffectiveForm MvPolynomial SearchHeights Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem polynomial_rings_eq_lem_4156 {b b' : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (le : b ≤ b') : PolynomialRingsNs194 b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem polynomial_rings_eq_lem_2432 {b : ℕ} {R S : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (e : ∀ y, S y ↔ R y) : PolynomialRingsNs194 b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem polynomial_rings_eq_lem_1636 (L : CardMvpolyPolyStruct G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (h' : PolynomialRingsNs194 b S) :
    PolynomialRingsNs194 (G (b + 2)) fun y => R y ∧ S y := by
  refine polynomial_rings_eq_lem_2432 (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact polynomial_rings_eq_lem_4156 h' (Nat.le_add_right _ _)
    · exact polynomial_rings_eq_lem_4156 h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem polynomial_rings_eq_of_mvpoly_poly_lem_86 (L : CardMvpolyPolyStruct G) (u w : V) :
    PolynomialRingsNs194 (G (linear_recurrence_exists_of_abs_lem (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  polynomial_rings_eq_lem_2432 ((L.zero Bool (X true - X false) _ le_rfl).core_arithmetic_eq_lem_22754 fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def core_arithmetic_prop_lem_2 {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def IsPolynomialRingsPropPred64 {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem polynomial_rings_eq_lem_4756 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (core_arithmetic_prop_lem_2 n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold core_arithmetic_prop_lem_2
  rw [dif_pos hi]
  cases core_arithmetic_eq_lem_15176 : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j core_arithmetic_eq_lem_15176

theorem polynomial_rings_prop_lem_1160 (L : CardMvpolyPolyStruct G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, PolynomialRingsNs194 b (T j)) (hb : G 0 ≤ b) (i : Fin n) : PolynomialRingsNs194 b (IsPolynomialRingsPropPred64 v T i) := by
  show PolynomialRingsNs194 b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact polynomial_rings_eq_lem_4156 (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact polynomial_rings_eq_lem_4156 (L.pure _ True 0) hb
    | inr j => exact (hT j).core_arithmetic_eq_lem_22754 (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem polynomial_rings_iff_lem_440 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (core_arithmetic_eq_lem_15176 : v i = some (.inr j)) :
    IsPolynomialRingsPropPred64 v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold IsPolynomialRingsPropPred64
  rw [core_arithmetic_eq_lem_15176]
  exact Iff.of_eq (congrArg (T j) e)

theorem polynomial_rings_prop_lem_568 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    IsPolynomialRingsPropPred64 v T i (Sum.elim y u) := by
  cases core_arithmetic_eq_lem_15176 : v i with
  | none => simp [IsPolynomialRingsPropPred64, core_arithmetic_eq_lem_15176]
  | some s =>
    cases s with
    | inl k => simp [IsPolynomialRingsPropPred64, core_arithmetic_eq_lem_15176]
    | inr j => exact (polynomial_rings_iff_lem_440 core_arithmetic_eq_lem_15176).2 (h j core_arithmetic_eq_lem_15176)

end Arithmetic2.EffectiveForm.PolynomialRingsNs490
