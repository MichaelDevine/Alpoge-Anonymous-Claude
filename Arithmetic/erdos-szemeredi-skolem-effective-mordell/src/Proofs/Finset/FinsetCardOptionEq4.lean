module

public import Proofs.Finset.FinsetCardOption46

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

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma eq_of_option_lem_22 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : AuxNs2813 Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : aux_sym_7063 Ψ o = some p) : aux_sym_3818 Ψ c p = c o := funext fun _ => aux_eq_lem_4527 h.aux_sym_7063 e
lemma eq_of_option_lem_54 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : aux_sym_3818 Ψ c p t = 1) : ∃ o, aux_sym_7063 Ψ o = some p := aux_eq_lem_10883 e

lemma AuxNs2657.aux_decl_831 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : AuxNs2657 e k) (r : R) (m j : ℕ) :
    m * aux_decl_458 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ aux_decl_458 (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.aux_decl_831 (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, aux_eq_lem_14946, aux_eq_lem_14946,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → zmodDef T) : J ⊕ J' → zmodDef T := Sum.elim (fun s => ι (e s % m)) 0

lemma sum_le_of_option_lem_5 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → zmodDef T) (c : zmodDef T × J → Option (Fin b) → F)
    (k : zmodDef T → J → Option (Fin b) → F) (φ : zmodDef T → J → Option (J ⊕ J'))
    (hφ : ∀ g, AuxNs3684 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, AuxNs2657 e (k g)) (γ : Fin b → F) (g : zmodDef T) :
    m * aux_decl_458 (fun s => aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) = aux_sym_47 γ) ≤
      ∑ j ∈ range m, aux_decl_458 (k (g - ι j) · = aux_sym_47 γ) + m * m := by
  have h1 : aux_decl_458 (fun s => aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) = aux_sym_47 γ) ≤
      ∑ j ∈ range m, aux_decl_458 fun s => k (g - ι j) s = aux_sym_47 γ ∧ (e s : ℕ) % m = j := by
    simp only [← aux_eq_lem_14946]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := eq_of_option_lem_54 (iff_of_option_lem_8.1 hs).1
    rw [eq_of_option_lem_22 (AuxNs2813.aux_sym_7617 fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := aux_lem_5666.1 (iff_of_option_lem_3.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).aux_decl_831 (aux_sym_47 γ) m j).trans (by simp [sum_add_distrib])

lemma le_of_sum_lem_10 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma aux_lt_lem_561 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → zmodDef T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (aux_sym_7789 T₁ i) 0, fun j => Fin.append 0 (aux_sym_7789 T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← aux_sym_845 hi, ← aux_sym_845 hi']
    exact congrArg aux_sym_8261 (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← aux_sym_845 hj, ← aux_sym_845 hj']
    exact congrArg aux_sym_8261 (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end aux_sym_4249.AuxNs385.aux_sym_9762
