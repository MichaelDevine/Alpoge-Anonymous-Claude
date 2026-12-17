module

public import Proofs.Matrix.MatrixNormLog

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma aux_iff_lem_1913 (p : Prop) : (aux_sym_294 p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma aux_eq_lem_4224 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : optionDef_97, ∀ c, a c = aux_sym_294 (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← aux_iff_lem_1913 (s = some c), ← aux_iff_lem_1913 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma sum_le_lem_14 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → optionDef_97, (aux_sym_294 (auxDef_7743 σ st) * aux_sym_294 (∀ v c, a v c = aux_sym_294 (st v = some c)) : aux_sym_7418) =
      aux_sym_294 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => aux_eq_lem_4224 (a v) (h v)
  have e : ∀ st : V → optionDef_97, (∀ v c, a v c = aux_sym_294 (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (aux_sym_294 (auxDef_7743 σ _))]
  rw [sum_eq_lem_921 s fun st => aux_sym_294 (auxDef_7743 σ st)]
  refine aux_eq_lem_4920 (forall_congr' fun c => ?_)
  simp only [hs _ c, aux_iff_lem_1913]

lemma sum_prod_le_lem_7 [Fintype B] (σ : ℕ) (g : V → optionDef_97 → aux_sym_7418) (g' : V → (Bool ⊕ B → F) → aux_sym_7418)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, aux_sym_294 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_prod_eq_lem_34, prod_mul_distrib, prod_eq_lem_128, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [sum_le_lem_14 σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_eq_lem_117 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → aux_sym_7418) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end aux_sym_4249.AuxNs385
