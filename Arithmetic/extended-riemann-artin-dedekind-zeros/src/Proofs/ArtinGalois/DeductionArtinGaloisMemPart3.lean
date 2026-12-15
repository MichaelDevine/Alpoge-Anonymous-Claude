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

theorem artin_galois_mem_of_lin_indep_sum_lem (α : M) (hα : LinearIndependent K fun τ : Gal(M/K) => τ α)
    (σ : Gal(M/K)) (hσ : ∀ τ : Gal(M/K), τ ∈ Subgroup.zpowers σ) (i : ℤ) (x : (v.adicCompletion K ⊗[K] M))
    (hx : x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i) (h_step_hyp_32424 : arithmeticAction K M (v.adicCompletion K) σ x - x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + 1)) :
    ∃ y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i, x - ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + 1) := by
  classical
  obtain ⟨B, hB, h_step_hyp_7594⟩ := artin_galois_iff_of_lin_indep_lem (v := v) α hα
  set c := B.repr x with hc
  have h_step_hyp_16156 : ∀ ρ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) ρ (B τ) = B (ρ * τ) := by
    intro ρ τ
    rw [hB, hB, matrix_sum_eq_lem_116, AlgEquiv.mul_apply]
  have hact : arithmeticAction K M (v.adicCompletion K) σ x = ∑ ρ : Gal(M/K), c (σ⁻¹ * ρ) • B ρ := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => c (σ⁻¹ * ρ) • B ρ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_step_hyp_16156]
    simp [Equiv.coe_mulLeft, inv_mul_cancel_left, hc]
  have h_step_hyp_27416 : ∀ ρ : Gal(M/K), B.repr (arithmeticAction K M (v.adicCompletion K) σ x) (σ * ρ) = c ρ := by
    intro ρ
    rw [hact, B.repr_sum_self]
    simp
  have h1 : ∀ ρ : Gal(M/K), Valued.v (c ρ - c (σ * ρ)) ≤ artinGaloisDef_718 (i + 1) := by
    intro ρ
    have := (h_step_hyp_7594 (i + 1) _).1 h_step_hyp_32424 (σ * ρ)
    rw [map_sub, Finsupp.sub_apply, h_step_hyp_27416] at this
    exact this
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, Valued.v (c (σ ^ k) - c 1) ≤ artinGaloisDef_718 (i + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : c (σ ^ (k + 1)) - c 1 = -(c (σ ^ k) - c (σ * σ ^ k)) + (c (σ ^ k) - c 1) := by
        rw [pow_succ']; ring
      rw [e1]
      refine Valuation.map_add_le _ ?_ ih
      rw [Valuation.map_neg]
      exact h1 _
  have core_arithmetic_eq_lem_7230 : ∀ τ : Gal(M/K), Valued.v (c τ - c 1) ≤ artinGaloisDef_718 (i + 1) := by
    intro τ
    have hτ : τ ∈ Submonoid.powers σ := (mem_powers_iff_mem_zpowers).2 (hσ τ)
    obtain ⟨k, rfl⟩ := hτ
    exact deriv_coeff_nat_deg_le_lem_6 k
  have hsum : ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ (c 1 • B 1) =
      ∑ τ : Gal(M/K), (fun _ => c 1) τ • B τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, h_step_hyp_16156, mul_one]
  refine ⟨c 1 • B 1, ?_, ?_⟩
  · rw [h_step_hyp_7594]
    intro τ
    rw [map_smul, B.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact (h_step_hyp_7594 i x).1 hx 1
    · simp
  · rw [hsum, h_step_hyp_7594]
    intro τ
    rw [map_sub, Finsupp.sub_apply, B.repr_sum_self]
    exact core_arithmetic_eq_lem_7230 τ

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
