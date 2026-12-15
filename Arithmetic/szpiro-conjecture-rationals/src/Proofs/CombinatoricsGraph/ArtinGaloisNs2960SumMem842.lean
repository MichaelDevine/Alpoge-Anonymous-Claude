module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core

theorem sum_mem_lem_842 {L M : Type} [Field L] [AddCommMonoid M] [Module L M] {ζ : L} {N : ℕ}
    (hζ : IsPrimitiveRoot ζ N) (v : ℕ → M) :
    ∑ k : Fin N, ∑ j ∈ Finset.range N, ζ ^ (j * (k : ℕ)) • v j = (N : L) • v 0 := by
  rw [Finset.sum_comm]
  have hsum : ∀ j ∈ Finset.range N,
      ∑ k : Fin N, ζ ^ (j * (k : ℕ)) • v j = (if j = 0 then (N : L) else 0) • v j := by
    intro j hj
    rw [← Finset.sum_smul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ (j * k)) N]
    split_ifs with h0
    · subst h0
      simp
    · have coeff_ne_zero_of_val_lem : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hj)
      simp_rw [pow_mul]
      rw [geom_sum_eq coeff_ne_zero_of_val_lem, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    simp only [Finset.mem_range, not_lt, Nat.le_zero] at h
    subst h
    simp

theorem combinatorics_graph_eq_lem_278 : SumStruct88 := by
  intro L _ d s ζ x g π u i hζ
  constructor
  · simp only [LinearRecurrenceSymbolsNs.ArtinGaloisStruct12, artinGaloisDef_1470, Bool.false_eq_true, ↓reduceIte, add_zero]
    have h := sum_mem_lem_842 (M := L) hζ (fun j => linearRecurrenceDef_50 u (x ((π ^ j) i)))
    simp only [smul_eq_mul, pow_zero, Equiv.Perm.one_apply] at h
    exact h
  · simp only [LinearRecurrenceSymbolsNs.deriv_sum_eq_lem_42, artinGaloisDef_1470]
    have h := sum_mem_lem_842 (M := Fin s → L) hζ
      (fun j => linearRecurrenceDef_34 u (x ((π ^ j) i)) • g ((π ^ j) i))
    simp only [pow_zero, Equiv.Perm.one_apply, smul_smul] at h ⊢
    exact h

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
