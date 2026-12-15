import Proofs.WittSubspace.FLogNormPart2
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPolyPart2

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex)

section PolynomialRingsNs304
variable {F : Type} [Field F] [NumberField F]

theorem ideal_norm_ideal_log_eq_lem_2 (x : 𝓞 F) : logNorm x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold logNorm
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem ideal_norm_ideal_prod_eq_lem {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem sum_prod_eq_lem_40 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    logNorm (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * logNorm (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [ideal_norm_ideal_log_eq_lem_2, ideal_norm_ideal_prod_eq_lem]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, ideal_norm_ideal_log_eq_lem_2]

theorem abs_sum_le_lem (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_le_lem_516 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := abs_sum_le_lem (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have core_arithmetic_eq_lem_23628 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem witt_subspace_le_lem_820 (hL : IsMvpolyPolyLePred26) : logHeightFinrankDef_2 (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [artinGaloisDef]

theorem abs_sum_prod_le_lem_6 (hL : IsMvpolyPolyLePred26) (x : 𝓞 F) (k : ℕ) : logHeightFinrankDef_2 (x ^ k) ≤ k * logHeightFinrankDef_2 x := by
  induction k with
  | zero => simpa using witt_subspace_le_lem_820 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem sum_prod_le_lem_44 (hL : IsMvpolyPolyLePred26) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    logHeightFinrankDef_2 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * logHeightFinrankDef_2 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_le_lem_820 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, abs_sum_prod_le_lem_6 hL (u a) (k a)]

end PolynomialRingsNs304

end Arithmetic2.F
