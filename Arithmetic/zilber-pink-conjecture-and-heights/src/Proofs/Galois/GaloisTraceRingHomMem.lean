import Mathlib
import Proofs.General.AlgHomProd
import Proofs.General.AlgHomEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

private theorem alg_hom_sum_mem_of_galois_lem [FiniteDimensional K M] [IsGalois K M] (y : F ⊗[K] M) :
    ∑ τ : M ≃ₐ[K] M, aux_sym_47 K M F τ y ∈ Set.range (algebraMap F (F ⊗[K] M)) := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c m =>
    refine ⟨algebraMap K F (Algebra.trace K M m) * c, ?_⟩
    simp only [aux_eq_lem_9421]
    rw [← TensorProduct.tmul_sum, ← _root_.trace_eq_sum_automorphisms,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    simp only [map_add, Finset.sum_add_distrib, ha', hb']

theorem alg_hom_eq_of_galois_lem_3 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M)
    (hx : ∀ τ : M ≃ₐ[K] M, aux_sym_47 K M F τ x = x) : ∃ c : F, x = algebraMap F (F ⊗[K] M) c := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : M, Algebra.trace K M n ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := (_root_.traceForm_nondegenerate K M).1 1 (fun n => by simpa using h n)
    exact one_ne_zero h1
  set m₀ : M := algebraMap K M (Algebra.trace K M n)⁻¹ * n with h_step_51321
  have hm₀ : Algebra.trace K M m₀ = 1 := by
    rw [h_step_51321, ← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hn]
  have hsum : ∑ τ : M ≃ₐ[K] M, τ m₀ = 1 := by
    rw [← _root_.trace_eq_sum_automorphisms, hm₀, map_one]
  obtain ⟨c, hc⟩ := alg_hom_sum_mem_of_galois_lem (K := K) (M := M) (F := F) (x * (1 ⊗ₜ[K] m₀))
  refine ⟨c, ?_⟩
  rw [hc]
  simp only [map_mul, hx, aux_eq_lem_9421]
  rw [← Finset.mul_sum, ← TensorProduct.tmul_sum, hsum, ← Algebra.TensorProduct.one_def, mul_one]

theorem alg_hom_eq_of_galois_lem_2 [FiniteDimensional K M] [IsGalois K M] (x : F ⊗[K] M) :
    ∃ c : F, aux_sym_2804 K M F x = algebraMap F (F ⊗[K] M) c := by
  classical
  apply alg_hom_eq_of_galois_lem_3
  intro ρ
  unfold aux_sym_2804
  rw [map_prod]
  simp only [← aux_sym_10662]
  exact Fintype.prod_equiv (Equiv.mulLeft ρ) _ _ (fun _ => rfl)

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
