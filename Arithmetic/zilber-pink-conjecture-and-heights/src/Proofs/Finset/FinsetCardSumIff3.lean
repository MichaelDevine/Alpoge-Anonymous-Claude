module
public import Proofs.Matrix.MatrixNormLog4

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma aux_iff_lem_1913 (p : Prop) : (aux_sym_294 p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [aux_sym_294, hp]

lemma aux_eq_lem_4224 (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : optionDef_97, ∀ c, a c = aux_sym_294 (s = some c) := by
  simp only [aux_sym_1225, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma sum_le_lem_14 (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → optionDef_97, (aux_sym_294 (auxDef_7743 σ st) * aux_sym_294 (∀ v c, a v c = aux_sym_294 (st v = some c)) : aux_sym_7418) =
      aux_sym_294 (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => aux_eq_lem_4224 (a v) (h v)
  have key : ∀ st : V → optionDef_97, (∀ v c, a v c = aux_sym_294 (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [aux_eq_lem_4920 (key _), mul_comm (aux_sym_294 (auxDef_7743 σ _) : aux_sym_7418), sum_eq_lem_921]
  refine aux_eq_lem_4920 (forall_congr' fun c => ?_)
  simp_rw [hs, aux_iff_lem_1913]

lemma sum_prod_le_lem_7 [Fintype B] (σ : ℕ) (g : V → optionDef_97 → aux_sym_7418) (g' : V → (Bool ⊕ B → F) → aux_sym_7418)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, aux_sym_294 (∀ c, b (.inl c) = aux_sym_294 (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, aux_sym_294 (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → optionDef_97, aux_sym_294 (auxDef_7743 σ st) * ∏ v, g v (st v)
      = ∑ st : V → optionDef_97, ∑ β : V → Bool ⊕ B → F,
          aux_sym_294 (auxDef_7743 σ st) * aux_sym_294 (∀ v c, β v (.inl c) = aux_sym_294 (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_eq_lem_128, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → optionDef_97,
          aux_sym_294 (auxDef_7743 σ st) * aux_sym_294 (∀ v c, β v (.inl c) = aux_sym_294 (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (sum_le_lem_14 σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_eq_lem_117 {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → aux_sym_7418) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end aux_sym_4249.AuxNs385
