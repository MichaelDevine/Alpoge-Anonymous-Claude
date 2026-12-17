import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.Galois.GaloisIntermediateFieldPolyIff
set_option autoImplicit false

namespace aux_sym_4033
theorem aux_sym_7689.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : AuxNs4222 T y) (ρ : Ω ≃ₐ[K] Ω) : AuxNs4222 T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (aux_sym_7689.aux_sym_4629 O i ρ))
  simpa using this

theorem aux_lem_17347 : algHomComapDef_10 → AuxNs85 := by
  intro aux_sym_3428 K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), AuxNs4222 T y := fun y m O t σ i => aux_sym_7689.aux_decl_371 (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := aux_sym_7689.aux_sym_638 s q
    exact aux_sym_7689.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, aux_sym_7689.aux_decl_204 s, aux_sym_7689.aux_sym_7594 s, aux_sym_7689.aux_sym_332 s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := aux_sym_7689.aux_decl_224 M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := aux_sym_3428 K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end aux_sym_4033
