import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

noncomputable section

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878

open IntermediateField

theorem artin_galois_iff_lem_642 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A]
    [Algebra F B] (φ : A →ₐ[F] B) (S : Set A) (z : A) :
    IsAlgebraic (adjoin F (φ '' S)) (φ z) ↔ IsAlgebraic (adjoin F S) z := by
  rw [← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq ((adjoin F S).equivMap φ) φ φ.toRingHom.injective
    (by ext; rfl)

theorem artin_galois_eq_lem_6224 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    {r : ℕ} (t : Fin r → k) (ht : IsTranscendenceBasis ℚ t) (a : k) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun l => algebraMap k K (t l)))
      (algebraMap k K a) := by
  have := (artin_galois_iff_lem_642 (IsScalarTower.toAlgHom ℚ k K) (Set.range t) a).mpr
    (ht.isAlgebraic_field.isAlgebraic a)
  rwa [← Set.range_comp] at this

theorem artin_galois_prop_lem_708 {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K]
    [Algebra k K] {p r : ℕ} (t : Fin r → k) (ht : IsTranscendenceBasis ℚ t) (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hτ : AlgebraicIndependent k τ)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i))
    (hg : AlgebraicIndependent k fun l : Fin p => f l.succ / f 0) {y : K}
    (hy : y ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range
      (Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l)))) y := by
  set E := adjoin k (Set.range τ ∪ Set.range f)
  have h_le_hyp_5570 : ∀ i, τ i ∈ E := fun i => subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  have hfE : ∀ i, f i ∈ E := fun i => subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  let h_step_hyp_11860 : Fin p → E := fun i => ⟨τ i, h_le_hyp_5570 i⟩
  let mvpolyPolyDef_420 : Fin p → E := fun l => ⟨f l.succ / f 0, E.div_mem (hfE _) (hfE _)⟩
  have hle : E ≤ (algebraicClosure (adjoin k (Set.range τ)) K).restrictScalars k := by
    refine adjoin_le_iff.mpr ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨τ i, subset_adjoin _ _ ⟨i, rfl⟩⟩ : adjoin k (Set.range τ)))
    · exact mem_algebraicClosure_iff.mpr (hf i)
  have h_step_hyp_60502 : IsTranscendenceBasis k h_step_hyp_11860 := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨AlgebraicIndependent.of_comp E.val hτ, isAlgebraic_adjoin_iff_top.mp ⟨fun z => ?_⟩⟩
    refine (artin_galois_iff_lem_642 E.val _ z).mp ?_
    rw [← Set.range_comp]
    exact mem_algebraicClosure_iff.mp (hle z.2)
  have hgi : AlgebraicIndependent k mvpolyPolyDef_420 := AlgebraicIndependent.of_comp E.val hg
  have hc : Algebra.trdeg k E ≤ Cardinal.mk (Fin p) := h_step_hyp_60502.cardinalMk_eq_trdeg.symm.le
  have h_eq_hyp_538 : IsTranscendenceBasis k mvpolyPolyDef_420 := hgi.isTranscendenceBasis_of_trdeg_le_of_finite hc
  have hT := (ht.sumElim_comp h_eq_hyp_538).isAlgebraic_field
  have :=
    (artin_galois_iff_lem_642 (IsScalarTower.toAlgHom ℚ E K) _ ⟨y, hy⟩).mpr (hT.isAlgebraic _)
  have h_eq_hyp_9734 : (IsScalarTower.toAlgHom ℚ E K) ∘ Sum.elim mvpolyPolyDef_420 (algebraMap k E ∘ t) =
      Sum.elim (fun l : Fin p => f l.succ / f 0) fun l : Fin r => algebraMap k K (t l) := by
    ext (l | l) <;> rfl
  rwa [← Set.range_comp, h_eq_hyp_9734] at this

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs878
