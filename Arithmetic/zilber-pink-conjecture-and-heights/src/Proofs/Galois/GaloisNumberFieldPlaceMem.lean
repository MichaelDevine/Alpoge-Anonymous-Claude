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

private theorem sum_prod_mem_of_finset_lem_48 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (a : Gal(M/K) → (v.adicCompletion K ⊗[K] M))
    (ha : ∀ τ, a τ ∈ aux_sym_5846 K M v α i) (s : Finset Gal(M/K)) :
    (∏ τ ∈ s, (1 + a τ)) - (1 + ∑ τ ∈ s, a τ) ∈ aux_sym_5846 K M v α (2 * i - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert τ s hτ ih =>
    rw [Finset.prod_insert hτ, Finset.sum_insert hτ]
    have hS : (∑ σ ∈ s, a σ) ∈ aux_sym_5846 K M v α i := AddSubgroup.sum_mem _ (fun σ _ => ha σ)
    have key : (1 + a τ) * (∏ σ ∈ s, (1 + a σ)) - (1 + (a τ + ∑ σ ∈ s, a σ)) =
        ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) + a τ * (∑ σ ∈ s, a σ) +
          a τ * ((∏ σ ∈ s, (1 + a σ)) - (1 + ∑ σ ∈ s, a σ)) := by ring
    rw [key]
    refine add_mem (add_mem ih ?_) ?_
    · have h1 := hmul i i _ _ (ha τ) hS
      rw [show (2 : ℤ) * i - c = i + i - c by ring]
      exact h1
    · have h2 := hmul i (2 * i - c) _ _ (ha τ) ih
      exact aux_le_lem_3120 α (by omega) h2

theorem sum_mem_lem_44 (α : M) (c : ℕ)
    (hmul : ∀ (i j : ℤ) (x y : (v.adicCompletion K ⊗[K] M)), x ∈ aux_sym_5846 K M v α i → y ∈ aux_sym_5846 K M v α j →
      x * y ∈ aux_sym_5846 K M v α (i + j - c))
    (i : ℤ) (hi : (c : ℤ) < i) (x : (v.adicCompletion K ⊗[K] M)) (hx : x ∈ aux_sym_5846 K M v α i) :
    aux_sym_2804 K M (v.adicCompletion K) (1 + x) - (1 + ∑ τ : Gal(M/K), aux_sym_47 K M (v.adicCompletion K) τ x) ∈
      aux_sym_5846 K M v α (i + 1) := by
  have h := sum_prod_mem_of_finset_lem_48 α c hmul i hi (fun τ => aux_sym_47 K M (v.adicCompletion K) τ x)
    (fun τ => aux_mem_lem_1461 α τ i x hx) Finset.univ
  have hn : aux_sym_2804 K M (v.adicCompletion K) (1 + x) =
      ∏ τ : Gal(M/K), (1 + aux_sym_47 K M (v.adicCompletion K) τ x) := by
    simp only [aux_sym_2804, map_add, map_one]
  rw [hn]
  exact aux_le_lem_3120 α (by omega) h

end aux_sym_141

end AuxNs5869

end AuxNs3766

end AuxNs288
