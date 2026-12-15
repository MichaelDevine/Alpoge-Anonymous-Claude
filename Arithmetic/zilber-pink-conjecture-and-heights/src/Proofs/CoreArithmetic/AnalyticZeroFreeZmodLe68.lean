module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

theorem zmod_le_lem_68 {q : ℕ} [NeZero q] (X : towerBound → ZMod q) (ω : towerBound) : 0 ≤ core_arithmetic_iff_lem_206 X ω ∧ core_arithmetic_iff_lem_206 X ω < q := by
  simp only [core_arithmetic_iff_lem_206]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt (X ω)⟩

private theorem norm_sum_le_lem_102 {k : ℕ} (hk : k < L.n) : (L.M k : ℤ) = (L.s : ℤ) * (L.M (k + 1) : ℤ) := by
  simp only [M, s]
  push_cast
  rw [← pow_add]
  congr 1
  have : L.n - k = (L.n - (k + 1)) + 1 := by omega
  rw [this]
  ring

theorem sum_mem_lem_1886 (j : ℕ) (hj : j ≤ L.n) (ω : towerBound) :
    L.absDef_414 j ω = (∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * core_arithmetic_iff_lem_206 (L.X (L.n - j + i)) ω +
      (L.s : ℤ) ^ j * core_arithmetic_iff_lem_206 L.Z ω) % (L.M (L.n - j) : ℤ) := by
  induction j with
  | zero =>
    simp only [absDef_414, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, Nat.sub_zero]
    have h1 : (L.M L.n : ℤ) = (((L.q₀ : ℕ) ^ L.b₀ : ℕ) : ℤ) := by simp [M]
    rw [h1]
    have h2 := zmod_le_lem_68 L.Z ω
    exact (Int.emod_eq_of_lt h2.1 h2.2).symm
  | succ j ih =>
    have hj' : j ≤ L.n := by omega
    have hlt : L.n - (j + 1) < L.n := by omega
    simp only [absDef_414]
    rw [ZMod.val_intCast, ih hj']
    have hM : (L.M (L.n - (j + 1)) : ℤ) = (L.s : ℤ) * (L.M (L.n - j) : ℤ) := by
      rw [L.norm_sum_le_lem_102 hlt]
      congr 3
      omega
    rw [hM]
    set S := ∑ i ∈ Finset.range j, (L.s : ℤ) ^ i * core_arithmetic_iff_lem_206 (L.X (L.n - j + i)) ω + (L.s : ℤ) ^ j * core_arithmetic_iff_lem_206 L.Z ω
    have core_arithmetic_eq_of_has_deriv_lem_2 : core_arithmetic_iff_lem_206 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * (S % (L.M (L.n - j) : ℤ)) =
        (core_arithmetic_iff_lem_206 (L.X (L.n - (j + 1))) ω + (L.s : ℤ) * S) +
          ((L.s : ℤ) * (L.M (L.n - j) : ℤ)) * (-(S / (L.M (L.n - j) : ℤ))) := by
      rw [Int.emod_def]
      ring
    rw [core_arithmetic_eq_of_has_deriv_lem_2, Int.add_mul_emod_self_left]
    congr 1
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.add_zero]
    have hidx : ∀ i ∈ Finset.range j, (L.s : ℤ) ^ (i + 1) * core_arithmetic_iff_lem_206 (L.X (L.n - (j + 1) + (i + 1))) ω =
        (L.s : ℤ) * ((L.s : ℤ) ^ i * core_arithmetic_iff_lem_206 (L.X (L.n - j + i)) ω) := by
      intro i _
      rw [show L.n - (j + 1) + (i + 1) = L.n - j + i by omega]
      ring
    rw [Finset.sum_congr rfl hidx, ← Finset.mul_sum]
    simp only [S, Nat.add_zero]
    ring

theorem sum_mem_lem_1766 {a a' : ℕ} (h : a = a') (ω : towerBound) : core_arithmetic_iff_lem_206 (L.X a) ω = core_arithmetic_iff_lem_206 (L.X a') ω := by
  subst h
  rfl

theorem sum_mem_lem_1586 (ω : towerBound) :
    L.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω = (∑ k ∈ Finset.range L.n, (L.s : ℤ) ^ k * core_arithmetic_iff_lem_206 (L.X k) ω + (L.s : ℤ) ^ L.n * core_arithmetic_iff_lem_206 L.Z ω) %
      (L.M 0 : ℤ) := by
  unfold matrix_linear_mem_of_mvpoly_poly_lem_134
  rw [Nat.sub_zero, L.sum_mem_lem_1886 L.n le_rfl ω]
  have hM : L.M (L.n - L.n) = L.M 0 := by rw [Nat.sub_self]
  rw [hM]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.sum_mem_lem_1766 (show L.n - L.n + i = i by omega) ω]

end CoreArithmeticNs884
end AnalyticZeroFree
