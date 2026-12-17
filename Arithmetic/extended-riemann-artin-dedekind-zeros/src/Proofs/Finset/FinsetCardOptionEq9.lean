module
public import Proofs.Finset.FinsetCardOption97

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
    {p : G × J} (e : aux_sym_7063 Ψ o = some p) : aux_sym_3818 Ψ c p = c o := by
  funext t
  exact aux_eq_lem_4527 h.aux_sym_7063 e
lemma eq_of_option_lem_54 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : aux_sym_3818 Ψ c p t = 1) : ∃ o, aux_sym_7063 Ψ o = some p := by
  exact aux_eq_lem_10883 e

lemma AuxNs2657.aux_decl_831 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : AuxNs2657 e k) (r : R) (m j : ℕ) :
    m * aux_decl_458 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ aux_decl_458 (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.aux_decl_831 (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold aux_decl_458
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨aux_sym_6198, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h aux_sym_6198 (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → zmodDef T) : J ⊕ J' → zmodDef T := Sum.elim (fun s => ι (e s % m)) 0

lemma sum_le_of_option_lem_5 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → zmodDef T) (c : zmodDef T × J → Option (Fin b) → F)
    (k : zmodDef T → J → Option (Fin b) → F) (φ : zmodDef T → J → Option (J ⊕ J'))
    (hφ : ∀ g, AuxNs3684 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, AuxNs2657 e (k g)) (γ : Fin b → F) (g : zmodDef T) :
    m * aux_decl_458 (fun s => aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) = aux_sym_47 γ) ≤
      ∑ j ∈ range m, aux_decl_458 (k (g - ι j) · = aux_sym_47 γ) + m * m := by
  have hΨ : AuxNs2813 (aux_sym_7617 (shift e m ι) φ) := AuxNs2813.aux_sym_7617 fun g => (hφ g).inj
  have sub : (univ.filter fun s => aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) = aux_sym_47 γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = aux_sym_47 γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := eq_of_option_lem_54 h1
    have hc := eq_of_option_lem_22 hΨ c ho
    rw [iff_of_option_lem_3, aux_lem_5666] at ho
    obtain ⟨hm1, aux_sym_3668⟩ := ho
    have h_step_6791 : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq aux_sym_3668
    have h_step_2030 := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← h_step_6791, ← h_step_2030, ← hs, hc]
  calc m * aux_decl_458 (fun s => aux_sym_3818 (aux_sym_7617 (shift e m ι) φ) c (g, s) = aux_sym_47 γ)
      ≤ m * ∑ j ∈ range m, aux_decl_458 (fun s => k (g - ι j) s = aux_sym_47 γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold aux_decl_458; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * aux_decl_458 (fun s => k (g - ι j) s = aux_sym_47 γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (aux_decl_458 (k (g - ι j) · = aux_sym_47 γ) + m) := sum_le_sum fun j _ => (hk _).aux_decl_831 _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma le_of_sum_lem_10 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma aux_lt_lem_561 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → zmodDef T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (aux_sym_7789 T₁ i) 0, fun j => Fin.append 0 (aux_sym_7789 T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : aux_sym_7789 T₁ i = aux_sym_7789 T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : aux_sym_7789 T₂ j = aux_sym_7789 T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← aux_sym_845 hi, e1, aux_sym_845 hi'], by rw [← aux_sym_845 hj, e2, aux_sym_845 hj']⟩

end
end aux_sym_4249.AuxNs385.aux_sym_9762
