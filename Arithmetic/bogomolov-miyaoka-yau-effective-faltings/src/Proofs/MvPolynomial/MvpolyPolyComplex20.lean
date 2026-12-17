import Proofs.Complex.RingHomComplex2

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open MvPolynomial Module AuxNs5946 AuxNs6225 RingHomComplexNs2
open scoped Classical

theorem aux_sym_9356 : auxDef_1221 := by
  intro hP aux_sym_5952 D T hR hH P _ V κ _ a R h_step_49178 aux_sym_2682 thin I _ S hS
  have d : complexDef_57 (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (aux_lem_11897 (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) aux_sym_2682 (.aux_decl_341 .id') fun _ => Sum.inl)
      (complex_eq_lem_482 D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, h_step_4093, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (h_step_49178.comp (.aux_decl_341 .id')) d
  obtain ⟨c, aux_sym_6077, hc⟩ := h_step_4093.aux_sym_250
  have aux_sym_2576 := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → aux_sym_7787 := S π ⟨aux_sym_7787, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ AuxNs9.numberFieldDef_25 fun F _ _ _ =>
      (∀ j, AuxStruct101 F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (RingHomComplexNs2.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : aux_sym_5460 p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, aux_sym_1323, aux_sym_1492⟩ := h2 F hF
    exact ⟨q, q0, aux_sym_1323.trans hp', aux_sym_1492⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(aux_sym_5952 (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, aux_sym_1323, aux_sym_1492⟩ := (key i).2 F hF
    exact ⟨q, q0, aux_sym_1323.trans (Nat.le_add_left _ _), aux_sym_1492⟩

end aux_sym_5167.aux_sym_7037
