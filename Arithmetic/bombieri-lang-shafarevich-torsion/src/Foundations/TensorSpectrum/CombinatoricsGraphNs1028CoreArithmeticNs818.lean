module
public import Foundations.TensorSpectrum.Trans

@[expose] public section

namespace CombinatoricsGraphNs1028
open Finset TensorSpectrum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) h_step_hyp_45792 {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def CoreArithmeticNs818 (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma CoreArithmeticNs818.mono {φ : (Λ → W) → α} (h : CoreArithmeticNs818 A φ) (hA : A ≤ A') : CoreArithmeticNs818 A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma CoreArithmeticNs818.convexMeasureDef_16 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    CoreArithmeticNs818 A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma CoreArithmeticNs818.mvpoly_poly_eq_lem (i : Λ) (ψ : W → α) : CoreArithmeticNs818 1 fun x => ψ (x i) :=
  CoreArithmeticNs818.convexMeasureDef_16 (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma CoreArithmeticNs818.IsCoreArithmeticEqPred2 {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : CoreArithmeticNs818 A φ) (h' : CoreArithmeticNs818 A' ψ)
    (g : α → β → γ) : CoreArithmeticNs818 (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      linear_recurrence_eq_lem_500 x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma CoreArithmeticNs818.const (a : α) : CoreArithmeticNs818 A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma CoreArithmeticNs818.polynomialRingsDef_42 (i : Λ) : CoreArithmeticNs818 1 fun x : Λ → W => x i := CoreArithmeticNs818.mvpoly_poly_eq_lem i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma core_arithmetic_le_lem_1202 (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma core_arithmetic_le_lem_4540 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := core_arithmetic_le_lem_1202 (z := z) (c.le_add_right c'); have := core_arithmetic_le_lem_1202 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma abs_eq_lem_82 {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma core_arithmetic_le_lem_1094 (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def CoreArithmeticNs3798 (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma CoreArithmeticNs3798.IsAbelianHeightsLePred24 (ι : Type) [Fintype ι] : CoreArithmeticNs3798 z (Fintype.card ι) ι := core_arithmetic_le_lem_1094 _
lemma CoreArithmeticNs3798.fin : CoreArithmeticNs3798 z 1 (Fin z) := by simp [CoreArithmeticNs3798]
lemma CoreArithmeticNs3798.sum_prod_mem_of_mvpoly_poly_lem [Fintype ι] [Fintype α] (h : CoreArithmeticNs3798 z c ι) (h' : CoreArithmeticNs3798 z c' α) : CoreArithmeticNs3798 z (c + c') (ι × α) := by
  simpa [CoreArithmeticNs3798] using abs_eq_lem_82 h h'
lemma CoreArithmeticNs3798.core_arithmetic_prop_lem_8 [Fintype ι] [Fintype α] (h : CoreArithmeticNs3798 z c ι) (h' : CoreArithmeticNs3798 z c' α) :
    CoreArithmeticNs3798 z (c + c' + 1) (ι ⊕ α) := by simpa [CoreArithmeticNs3798] using core_arithmetic_le_lem_4540 h h'
lemma CoreArithmeticNs3798.mono [Fintype ι] (h : CoreArithmeticNs3798 z c ι) (h' : c ≤ c') : CoreArithmeticNs3798 z c' ι := le_trans h (core_arithmetic_le_lem_1202 h')

end
end CombinatoricsGraphNs1028
