import Mathlib
import Proofs.General.AlgHomEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem finset_prod_eq_of_alg_hom_lem_3 [FiniteDimensional K M] (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[K] M, τ ∈ Subgroup.zpowers σ) (x : F ⊗[K] M) :
    aux_sym_2804 K M F x = ∏ i ∈ Finset.range (orderOf σ), aux_sym_47 K M F (σ ^ i) x := by
  unfold aux_sym_2804
  symm
  refine Finset.prod_nbij (fun i => σ ^ i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' : a < orderOf σ := Finset.mem_range.mp ha
    have hb' : b < orderOf σ := Finset.mem_range.mp hb
    exact pow_injOn_Iio_orderOf ha' hb' hab
  · intro τ _
    obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr (hσ τ)
    refine ⟨k % orderOf σ, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos σ)))
    · simp only
      rw [pow_mod_orderOf]
      exact hk
  · intro _ _
    rfl

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
