import Proofs.NumberField.NumberFieldPlaceFinrank66
import Proofs.NumberField.NumberFieldMvpolyFinrank131

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

section AuxNs1002
variable {F : Type} [Field F] [NumberField F]

theorem ideal_log_eq_lem_4 (x : 𝓞 F) : aux_sym_4393 x = Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  unfold aux_sym_4393
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]

theorem ideal_prod_eq_lem_2 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) :
    Ideal.absNorm (Ideal.span {∏ j, u j ^ k j}) = ∏ j, Ideal.absNorm (Ideal.span {u j}) ^ k j := by
  rw [← Ideal.prod_span_singleton, map_prod]
  simp only [← Ideal.span_singleton_pow, map_pow]

theorem sum_prod_eq_lem_6 {ι : Type} [Fintype ι] (u : ι → 𝓞 F) (k : ι → ℕ) (hu : ∀ j, u j ≠ 0) :
    aux_sym_4393 (∏ j, u j ^ k j) = ∑ j, (k j : ℝ) * aux_sym_4393 (u j) := by
  have hn : ∀ j, (Ideal.absNorm (Ideal.span {u j}) : ℝ) ≠ 0 := fun j => by
    rw [Nat.cast_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hu j
  rw [ideal_log_eq_lem_4, ideal_prod_eq_lem_2]
  push_cast
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (hn j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.log_pow, ideal_log_eq_lem_4]

theorem finset_sum_eq_lem_2 (n : ℕ) : (∑ i ∈ Finset.range n, (i + 1)) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

theorem sum_le_lem_153 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have h1 : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2)]
  have h2 := finset_sum_eq_lem_2 (r ^ 2)
  have h3 : 4 ≤ r ^ 2 := by nlinarith
  have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h5 : 4 * r ^ 2 ≤ r ^ 4 := by rw [h4]; exact Nat.mul_le_mul_right _ h3
  have aux_sym_10106 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

theorem aux_le_lem_6452 (hL : auxDef_4380) : aux_sym_2211 (1 : 𝓞 F) ≤ 0 := by
  have h := ((hL F 0 0).2.2.2.2.2.2.2 1).1
  rw [Int.cast_one] at h
  rw [h]; simp [aux_sym_17]

theorem aux_le_lem_8553 (hL : auxDef_4380) (x : 𝓞 F) (k : ℕ) : aux_sym_2211 (x ^ k) ≤ k * aux_sym_2211 x := by
  induction k with
  | zero => simpa using aux_le_lem_6452 hL
  | succ k ih => rw [pow_succ]; push_cast; linarith [(hL F (x ^ k) x).1]

theorem sum_prod_le_of_finset_lem_12 (hL : auxDef_4380) {ι : Type} (s : Finset ι) (u : ι → 𝓞 F) (k : ι → ℕ) :
    aux_sym_2211 (∏ j ∈ s, u j ^ k j) ≤ ∑ j ∈ s, (k j : ℝ) * aux_sym_2211 (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_le_lem_6452 hL
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [(hL F (u a ^ k a) (∏ j ∈ s, u j ^ k j)).1, aux_le_lem_8553 hL (u a) (k a)]

end AuxNs1002

end aux_sym_5167.F
