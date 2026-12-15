module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLe

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma core_arithmetic_iff_lem_950 (p : Prop) : (propIndicator p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma core_arithmetic_eq_lem_6400 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : tensorLiouvilleDef_140, ∀ c, a c = propIndicator (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← core_arithmetic_iff_lem_950 (s = some c), ← core_arithmetic_iff_lem_950 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma abs_le_of_sum_lem_2 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → tensorLiouvilleDef_140, (propIndicator (IsAbsSumLePred26 σ st) * propIndicator (∀ v c, a v c = propIndicator (st v = some c)) : ConvexMeasureNs1494) =
      propIndicator (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => core_arithmetic_eq_lem_6400 (a v) (h v)
  have e : ∀ st : V → tensorLiouvilleDef_140, (∀ v c, a v c = propIndicator (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (propIndicator (IsAbsSumLePred26 σ _))]
  rw [sum_exists_lem_338 s fun st => propIndicator (IsAbsSumLePred26 σ st)]
  refine core_arithmetic_eq_lem_7614 (forall_congr' fun c => ?_)
  simp only [hs _ c, core_arithmetic_iff_lem_950]

lemma abs_prod_le_of_sum_lem_2 [Fintype B] (σ : ℕ) (g : V → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (g' : V → (Bool ⊕ B → F) → ConvexMeasureNs1494)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, propIndicator (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_prod_eq_lem_138, prod_mul_distrib, prod_eq_lem_438, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [abs_le_of_sum_lem_2 σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_eq_lem_398 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → ConvexMeasureNs1494) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end PlacedTensorLiouville.PlaquetteModels
