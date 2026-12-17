module
public import Foundations.Finset.FinsetCardIInter

@[expose] public section

namespace aux_sym_10366
open Finset aux_sym_6343
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) h_step_40440 {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def aux_sym_2032 (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma aux_sym_2032.mono {φ : (Λ → W) → α} (h : aux_sym_2032 A φ) (hA : A ≤ A') : aux_sym_2032 A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma aux_sym_2032.aux_decl_157 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    aux_sym_2032 A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma aux_sym_2032.aux_sym_62 (i : Λ) (ψ : W → α) : aux_sym_2032 1 fun x => ψ (x i) :=
  aux_sym_2032.aux_decl_157 (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma aux_sym_2032.aux_sym_105 {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : aux_sym_2032 A φ) (h' : aux_sym_2032 A' ψ)
    (g : α → β → γ) : aux_sym_2032 (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, aux_sym_5336, aux_sym_5555⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      aux_sym_5555 x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma aux_sym_2032.const (a : α) : aux_sym_2032 A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma aux_sym_2032.aux_sym_353 (i : Λ) : aux_sym_2032 1 fun x : Λ → W => x i := aux_sym_2032.aux_sym_62 i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma aux_sym_2007 (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma aux_sym_7340 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := aux_sym_2007 (z := z) (c.le_add_right c'); have := aux_sym_2007 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma aux_lem_1546 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma aux_le_lem_1591 (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def aux_sym_10453 (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma aux_sym_10453.aux_sym_2745 (ι : Type) [Fintype ι] : aux_sym_10453 z (Fintype.card ι) ι := aux_le_lem_1591 _
lemma aux_sym_10453.fin : aux_sym_10453 z 1 (Fin z) := by simp [aux_sym_10453]
lemma aux_sym_10453.aux_decl_100 [Fintype ι] [Fintype α] (h : aux_sym_10453 z c ι) (h' : aux_sym_10453 z c' α) : aux_sym_10453 z (c + c') (ι × α) := by
  simpa [aux_sym_10453] using aux_lem_1546 h h'
lemma aux_sym_10453.aux_sym_39 [Fintype ι] [Fintype α] (h : aux_sym_10453 z c ι) (h' : aux_sym_10453 z c' α) :
    aux_sym_10453 z (c + c' + 1) (ι ⊕ α) := by simpa [aux_sym_10453] using aux_sym_7340 h h'
lemma aux_sym_10453.mono [Fintype ι] (h : aux_sym_10453 z c ι) (h' : c ≤ c') : aux_sym_10453 z c' ι := le_trans h (aux_sym_2007 h')

end
end aux_sym_10366
