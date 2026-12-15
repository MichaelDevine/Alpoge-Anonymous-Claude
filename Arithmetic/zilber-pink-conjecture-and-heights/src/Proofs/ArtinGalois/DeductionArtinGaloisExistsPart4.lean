import Mathlib
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart3

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

theorem artin_galois_exists_of_lin_indep_sum_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i)
    (matrix_linear_mem_lem_1702 : ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + 1)) :
    ∃ y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i, x - (y - arithmeticAction K M (v.adicCompletion K) σ y) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_step_hyp_7594⟩ := artin_galois_iff_of_lin_indep_lem (v := v) α hα
  have hact : ∀ ρ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, matrix_sum_eq_lem_116, AlgEquiv.mul_apply]
  have hxi : ∀ τ, Valued.v (B.repr x τ) ≤ artinGaloisDef_718 i := (h_step_hyp_7594 i x).1 hx
  set S : v.adicCompletion K := ∑ τ, B.repr x τ with hS
  have hsum : ∑ ρ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) ρ x = S • ∑ μ, B μ := by
    conv_lhs => rw [← B.sum_repr x]
    simp only [map_sum, map_smul, hact]
    rw [Finset.sum_comm, hS, Finset.sum_smul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  have h_eq_hyp_9568 : Valued.v S ≤ artinGaloisDef_718 (i + 1) := by
    have h1 := (h_step_hyp_7594 (i + 1) _).1 matrix_linear_mem_lem_1702 1
    rw [hsum] at h1
    simpa [Finsupp.single_apply] using h1
  have hk : ∀ τ : Gal(M/K), ∃ k : ℕ, σ ^ k = τ := fun τ =>
    (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr (hσ τ))
  choose k hk using hk
  set Y := ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) with h_step_hyp_54166
  have hY : arithmeticAction K M (v.adicCompletion K) σ Y =
      ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) := by
    simp only [h_step_hyp_54166, map_sum, map_smul, hact, pow_succ']
  have core_arithmetic_exists_lem_630 : ∀ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ j) -
      ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)) =
      B.repr x τ • B 1 - B.repr x τ • B τ := by
    intro τ
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j => B.repr x τ • B (σ ^ j)),
      pow_zero, hk τ]
  have key : x - (-Y - arithmeticAction K M (v.adicCompletion K) σ (-Y)) = S • B 1 := by
    rw [map_neg, hY]
    calc x - (-Y - -∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1)))
        = x + (Y - ∑ τ, ∑ j ∈ Finset.range (k τ), B.repr x τ • B (σ ^ (j + 1))) := by abel
      _ = x + ∑ τ, (B.repr x τ • B 1 - B.repr x τ • B τ) := by
        rw [h_step_hyp_54166, ← Finset.sum_sub_distrib]
        simp only [core_arithmetic_exists_lem_630]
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
    refine ⟨S, 1, h_eq_hyp_9568, ?_⟩
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
