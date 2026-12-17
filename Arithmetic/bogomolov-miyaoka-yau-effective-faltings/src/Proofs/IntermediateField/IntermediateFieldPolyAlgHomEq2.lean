import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem aux_decl_154 {α γ : Type} (C : α → Prop) (D : γ → Prop) (g : α → γ) (φ : α → ℤ) (h : {x | φ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x ∧ D (g x)), φ x = ∑ᶠ (c) (_ : D c), ∑ᶠ (x) (_ : C x ∧ g x = c), φ x := by
  rw [sum_eq_of_finset_lem_29 _ _ h.toFinset fun x _ hx => h.mem_toFinset.2 hx,
    sum_eq_of_finset_lem_29 D _ (h.toFinset.image g) fun c _ hc => by_contra fun hh => hc (by
      rw [sum_eq_of_finset_lem_29 _ _ ∅ fun x h1 h2 => absurd (Finset.mem_image.2 ⟨x, h.mem_toFinset.2 h2, h1.2⟩) hh]
      simp),
    ← Finset.sum_fiberwise_of_maps_to (t := (h.toFinset.image g).filter D) (g := g) fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_image_of_mem g hx.1, hx.2.2⟩]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [sum_eq_of_finset_lem_29 _ _ h.toFinset fun x _ hx => h.mem_toFinset.2 hx]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter] at hc ⊢
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2 ▸ hc.2⟩, h.2.2⟩⟩

private theorem aux_decl_341 {ι : Type} [Fintype ι] {α : ι → Type} (C : (Σ i, α i) → Prop) (φ : (Σ i, α i) → ℤ)
    (h : ∀ i, {x | φ ⟨i, x⟩ ≠ 0}.Finite) :
    ∑ᶠ (β) (_ : C β), φ β = ∑ i, ∑ᶠ (x) (_ : C ⟨i, x⟩), φ ⟨i, x⟩ := by
  rw [sum_eq_of_finset_lem_29 _ _ (Finset.univ.sigma fun i => (h i).toFinset) fun x _ hx => by simpa using hx,
    Finset.sum_filter, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by
    rw [sum_eq_of_finset_lem_29 _ _ (h i).toFinset fun x _ hx => (h i).mem_toFinset.2 hx, Finset.sum_filter]

private theorem sum_prod_eq_of_poly_lem_3 {k ι : Type} [Field k] (s : Finset ι) (P : ι → Polynomial k) (h : ∀ i, P i ≠ 0) (l : k) :
    (∏ i ∈ s, P i).rootMultiplicity l = ∑ i ∈ s, (P i).rootMultiplicity l := by
  induction s using Finset.induction_on with
  | empty => simpa using rootMultiplicity_C (1 : k) l
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      rootMultiplicity_mul (mul_ne_zero (h i) (Finset.prod_ne_zero_iff.2 fun i _ => h i)), ih]

theorem aux_lem_6190 : auxDef_4377 := by
  intro hC hP hG hK hN hF hR L Ω F _ _ _ _ _ _ b S V hb hV f a l hf ha
  have k := hK L Ω F b S V hb hV
  have aux_sym_8905 := hP L Ω b hb
  have g : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  obtain ⟨p, q, p', q', P, Q, hp, hq, q0, n1, e, aux_sym_6544⟩ := hN L Ω F b S V hb hV f a hf fun i => (ha i).le
  have a0 : a ≠ 0 := fun h => by simpa [h] using ha S.pos.some
  have aux_sym_6612 := fun i => (hV.aux_iff_lem_2068 (ha i).le).1 (ha i)
  have aux_sym_1323 : q ≠ 0 := fun h => q0 ((aux_sym_8905.size _ _ hq).2.2 (by simp [(aux_sym_8905.zero q).2 h]))
  have up := hF Ω F f a p q ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1 a0 aux_sym_1323 n1
  have aux_sym_9054 := fun i => hF L (S.K i) _ _ _ _ ((k.aux_sym_3533 i f).1 (g i)).2 (aux_sym_6612 i) (aux_sym_6544 i).1 (aux_sym_6544 i).2
  have e0 : q' * ∏ i, P i ≠ 0 := mul_ne_zero q0 (Finset.prod_ne_zero_iff.2 fun i _ => (aux_sym_9054 i).1)
  have e1 := congrArg (fun u => (rootMultiplicity l u : ℤ)) e
  simp only [rootMultiplicity_mul e0, rootMultiplicity_mul (e ▸ e0), sum_prod_eq_of_poly_lem_3 _ _ fun i => (aux_sym_9054 i).1,
    sum_prod_eq_of_poly_lem_3 _ _ fun i => (aux_sym_6544 i).1, Nat.cast_add, Nat.cast_sum] at e1
  have fin : ∀ u : Polynomial Ω, u ≠ 0 → {c | b (c - algebraMap L Ω l) < 1 ∧ (u.rootMultiplicity c : ℤ) ≠ 0}.Finite :=
    fun u hu => (finite_setOf_isRoot hu).subset fun c h => by_contra fun hh =>
      h.2 (by simp [rootMultiplicity_eq_zero hh])
  rw [aux_decl_154 _ (fun c => b (c - algebraMap L Ω l) < 1) _ _ (hC.fld_2726 Ω F a a0),
    aux_decl_341 _ (fun β : S.aux_sym_10325 => β.2.aux_sym_61 (V.red β.1 a)) fun i => hC.fld_2726 L (S.K i) _ (aux_sym_6612 i)]
  simp only [up.2, AuxStruct285.aux_sym_8954, AuxStruct285.ev, fun i => (aux_sym_9054 i).2, Finset.sum_sub_distrib]
  have h1 := sum_eq_lem_128 (fun c => b (c - algebraMap L Ω l) < 1)
    (φ := fun c => (p.rootMultiplicity c : ℤ) - q.rootMultiplicity c)
    (((fin p up.1).union (fin q aux_sym_1323)).subset fun c h => by
      by_contra hh
      simp only [Set.mem_union, Set.mem_setOf_eq, h.1, true_and, not_or, not_not] at hh
      exact h.2 (by rw [hh.1, hh.2, sub_self])) (fin q aux_sym_1323)
  simp only [sub_add_cancel] at h1
  rw [hR L Ω b hb p p' l hp (left_ne_zero_of_mul (e ▸ e0)), hR L Ω b hb q q' l hq q0] at h1
  omega

end aux_sym_5167.AuxNs6291.AuxNs6813
