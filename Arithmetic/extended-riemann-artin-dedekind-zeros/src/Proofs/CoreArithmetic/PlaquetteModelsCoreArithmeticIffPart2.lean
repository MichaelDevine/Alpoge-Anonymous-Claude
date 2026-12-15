module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumLePart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma core_arithmetic_iff_lem_950 (p : Prop) : (propIndicator p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [propIndicator, hp]

lemma core_arithmetic_eq_lem_6400 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : tensorLiouvilleDef_140, ∀ c, a c = propIndicator (s = some c) := by
  simp only [tensor_liouville_eq_lem_104, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma abs_le_of_sum_lem_2 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → tensorLiouvilleDef_140, (propIndicator (IsAbsSumLePred26 σ st) * propIndicator (∀ v c, a v c = propIndicator (st v = some c)) : ConvexMeasureNs1494) =
      propIndicator (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => core_arithmetic_eq_lem_6400 (a v) (h v)
  have key : ∀ st : V → tensorLiouvilleDef_140, (∀ v c, a v c = propIndicator (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [core_arithmetic_eq_lem_7614 (key _), mul_comm (propIndicator (IsAbsSumLePred26 σ _) : ConvexMeasureNs1494), sum_exists_lem_338]
  refine core_arithmetic_eq_lem_7614 (forall_congr' fun c => ?_)
  simp_rw [hs, core_arithmetic_iff_lem_950]

lemma abs_prod_le_of_sum_lem_2 [Fintype B] (σ : ℕ) (g : V → tensorLiouvilleDef_140 → ConvexMeasureNs1494) (g' : V → (Bool ⊕ B → F) → ConvexMeasureNs1494)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, propIndicator (∀ c, b (.inl c) = propIndicator (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, propIndicator (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → tensorLiouvilleDef_140, propIndicator (IsAbsSumLePred26 σ st) * ∏ v, g v (st v)
      = ∑ st : V → tensorLiouvilleDef_140, ∑ β : V → Bool ⊕ B → F,
          propIndicator (IsAbsSumLePred26 σ st) * propIndicator (∀ v c, β v (.inl c) = propIndicator (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_eq_lem_438, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → tensorLiouvilleDef_140,
          propIndicator (IsAbsSumLePred26 σ st) * propIndicator (∀ v c, β v (.inl c) = propIndicator (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (abs_le_of_sum_lem_2 σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_eq_lem_398 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → ConvexMeasureNs1494) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end PlacedTensorLiouville.PlaquetteModels
