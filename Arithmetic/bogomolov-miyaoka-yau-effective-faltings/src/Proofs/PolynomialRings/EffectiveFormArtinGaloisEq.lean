import Proofs.CoreArithmetic.CoreArithmeticNs2914CoreArithmeticEq

noncomputable section

namespace Arithmetic2.EffectiveForm

open MvPolynomial Module DynamicalSetting Parshin CoreArithmeticNs2914
open scoped Classical

theorem artin_galois_eq_lem_8928 : IsArtinGaloisEqPred154 := by
  intro hP matrix_eq_zero_lem_168 D T hR hH P _ V κ _ a R val_fld_5940 derivDef_48 thin I _ S hS
  have d : IsPolynomialRingsEqPred78 (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (core_arithmetic_eq_of_computable_lem_28 (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) derivDef_48 (.matrixDetDef .id') fun _ => Sum.inl)
      (core_arithmetic_eq_lem_16418 D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, h_step_hyp_4666, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (val_fld_5940.comp (.matrixDetDef .id')) d
  obtain ⟨c, prod_eq_of_matrix_sum_lem, hc⟩ := h_step_hyp_4666.ncard_eq_lem
  have core_arithmetic_eq_lem_5630 := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → ArtinGaloisStruct462 := S π ⟨ArtinGaloisStruct462, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ WittSubspaceNs2.FinPlaceStruct2 fun F _ _ _ =>
      (∀ j, ArtinGaloisNs846 F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (CoreArithmeticNs2914.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : linear_recurrence_exists_of_abs_lem p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h2 F hF
    exact ⟨q, q0, witt_subspace_eq_lem_336.trans hp', core_arithmetic_exists_lem_182⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(matrix_eq_zero_lem_168 (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (key i).2 F hF
    exact ⟨q, q0, witt_subspace_eq_lem_336.trans (Nat.le_add_left _ _), core_arithmetic_exists_lem_182⟩

end Arithmetic2.EffectiveForm
