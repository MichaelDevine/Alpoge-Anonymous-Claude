module
public import Proofs.ZMod.ZmodDefs

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

namespace AuxNs1641
variable (L : AuxNs1641)

theorem le_of_zmod_lem_38 {q : ℕ} [NeZero q] (X : aux_sym_1797 → ZMod q) (ω : aux_sym_1797) : 0 ≤ aux_sym_1850 X ω ∧ aux_sym_1850 X ω < q := by
  simp only [aux_sym_1850]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem aux_eq_lem_11205 {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem finset_sum_eq_lem_151 (j : ℕ) (hj : j ≤ L.n) (ω : aux_sym_1797) :
    L.auxDef_10203 j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * aux_sym_1850 (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * aux_sym_1850 L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [auxDef_10203, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := le_of_zmod_lem_38 L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [auxDef_10203]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.aux_eq_lem_11205 hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * aux_sym_1850 (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * aux_sym_1850 L.Z ω
    have aux_sym_8919 : aux_sym_1850 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (aux_sym_1850 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [aux_sym_8919, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * aux_sym_1850 (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * aux_sym_1850 (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem aux_eq_lem_13635 {a a' : ℕ} (h : a = a') (ω : aux_sym_1797) : aux_sym_1850 (L.X a) ω = aux_sym_1850 (L.X a') ω := by
  subst h
  rfl

theorem finset_sum_eq_lem_124 (ω : aux_sym_1797) :
    L.aux_sym_7269 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * aux_sym_1850 (L.X k) ω + (L.s : ℤ) ^ L.n * aux_sym_1850 L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold aux_sym_7269
  rw [Nat.sub_zero, L.finset_sum_eq_lem_151 L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.aux_eq_lem_13635 (show L.n - L.n + i = i by omega) ω]

end AuxNs1641
end aux_sym_9833
