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

private theorem sum_prod_mem_lem_212 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i → y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      x * y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact artin_galois_le_lem_1070 α (by omega) h2

theorem sum_mem_lem_2154 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i → y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α j →
      x * y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ polynomial_rings_ne_zero_of_matrix_abs_lem K M v α i) :
    norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), arithmeticAction K M (v.adicCompletion K) τ x) ∈
      polynomial_rings_ne_zero_of_matrix_abs_lem K M v α (i + 1) := by
  have h := sum_prod_mem_lem_212 α c hmul i hi (fun τ => arithmeticAction K M (v.adicCompletion K) τ x)
    (fun τ => artin_galois_mem_lem_742 α τ i x hx) Finset.univ
  have hn : norm_integral_eq_of_measurable_lem K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + arithmeticAction K M (v.adicCompletion K) τ x) := by
    simp only [norm_integral_eq_of_measurable_lem, map_add, map_one]
  rw [hn]
  exact artin_galois_le_lem_1070 α (by omega) h

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
