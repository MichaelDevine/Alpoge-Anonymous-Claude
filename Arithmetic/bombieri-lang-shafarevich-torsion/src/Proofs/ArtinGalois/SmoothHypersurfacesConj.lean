import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.ArtinGalois.ArtinGaloisNs2232Iff44
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem ArtinGaloisNs2232.conj {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : Set K} {y : Ω} (h : ArtinGaloisNs1938 T y) (ρ : Ω ≃ₐ[K] Ω) : ArtinGaloisNs1938 T (ρ y) := fun O m σ i => by
  have := congrArg ρ (h _ (fun t q => ValuationSubring.mem_comap.2 (Set.mem_of_eq_of_mem (ρ.commutes t) (m t q))) _ (ArtinGaloisNs2232.val_lt_lem_128 O i ρ))
  simpa using this

theorem artin_galois_mem_lem_712 : ArtinGaloisStruct380 → WittSubspaceNs20 := by
  intro absDef_184 K Ω _ _ _ _ _ T s h
  have u : ∀ y ∈ IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω), ArtinGaloisNs1938 T y := fun y m O t σ i => ArtinGaloisNs2232.abs_exists_lem (fun z q => by
    obtain ⟨y, m, ρ, rfl⟩ := ArtinGaloisNs2232.IsMvpolyPolyCoeffNeZeroPred s q
    exact ArtinGaloisNs2232.conj (h y m) ρ O t σ i) m
  refine ⟨_, rfl, ArtinGaloisNs2232.deriv_eq_lem_6 s, ArtinGaloisNs2232.galois_mem_lem_4 s, ArtinGaloisNs2232.artinGaloisDef_56 s, u, ?_⟩
  generalize IntermediateField.adjoin K (⋃ y ∈ s, (minpoly K y).rootSet Ω) = M at u
  intro O t σ i
  have := ArtinGaloisNs2232.core_arithmetic_eq_lem_154 M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨O', σ', rfl, i', e⟩ := absDef_184 K M Ω O σ i
  exact AlgEquiv.ext fun x => Subtype.ext ((e x).symm.trans (u x x.2 O' t σ' i'))
end SmoothHypersurfaces
