module
public import Proofs.Galois.GaloisNumberFieldMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core

theorem finset_sum_eq_lem_70 {L M : Type} [Field L] [AddCommMonoid M] [Module L M] {ζ : L} {N : ℕ}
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
    · have aux_sym_8036 : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.mp hj)
      simp_rw [pow_mul]
      rw [geom_sum_eq aux_sym_8036, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]
  rw [Finset.sum_congr rfl hsum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    simp only [Finset.mem_range, not_lt, Nat.le_zero] at h
    subst h
    simp

theorem aux_lem_1744 : sumDef_128 := by
  intro L _ d s ζ x g π u i hζ
  constructor
  · simp only [AuxNs323.aux_sym_363, auxDef_12738, Bool.false_eq_true, ↓reduceIte, add_zero]
    have h := finset_sum_eq_lem_70 (M := L) hζ (fun j => auxDef_3566 u (x ((π ^ j) i)))
    simp only [smul_eq_mul, pow_zero, Equiv.Perm.one_apply] at h
    exact h
  · simp only [AuxNs323.aux_sym_5438, auxDef_12738]
    have h := finset_sum_eq_lem_70 (M := Fin s → L) hζ
      (fun j => auxDef_2744 u (x ((π ^ j) i)) • g ((π ^ j) i))
    simp only [pow_zero, Equiv.Perm.one_apply, smul_smul] at h ⊢
    exact h

end aux_sym_5167.aux_sym_10678.AuxNs6472
