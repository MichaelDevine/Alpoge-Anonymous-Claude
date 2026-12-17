import Mathlib
import Proofs.Galois.GaloisNumberFieldPlaceEq14

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace aux_sym_141

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem mem_of_lin_indep_subgroup_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ aux_sym_5846 K M v α i)
    (aux_sym_6778 : ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ x ∈ aux_sym_5846 K M v α (i + 1)) :
    ∃ y ∈ aux_sym_5846 K M v α i, x - (y - aux_sym_47 K M (v.adicCompletion K) σ y) ∈ aux_sym_5846 K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_step_6662⟩ := valuation_iff_of_lin_indep_lem (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, aux_eq_lem_9421, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ auxDef_6222 i := (h_step_6662 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have h_step_54617 : Valued.v S ≤ auxDef_6222 (i + 1) := by
    have h1 := (h_step_6662 (i + 1) _).1 aux_sym_6778 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with h_step_47949
  have hY : aux_sym_47 K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [h_step_47949, map_sum, map_smul, hact, pow_succ']
  have aux_sym_5024 : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - aux_sym_47 K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [h_step_47949, ← Finset.sum_sub_distrib]
        simp only [aux_sym_5024]
      _ = S • B 1 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← hS, B.sum_repr]
        abel
  refine ⟨-Y, ?_, ?_⟩
  · refine neg_mem (sum_mem fun τ _ => sum_mem fun j _ => ?_)
    apply AddSubgroup.subset_closure
    refine ⟨B.repr x τ, σ ^ j, hxi τ, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [key]
    apply AddSubgroup.subset_closure
    refine ⟨S, 1, h_step_54617, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
