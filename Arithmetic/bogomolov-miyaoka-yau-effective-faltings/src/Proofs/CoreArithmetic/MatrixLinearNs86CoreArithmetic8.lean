import Proofs.CoreArithmetic.MatrixLinearNs86SumExists8

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Module
open scoped Classical

theorem CoreArithmeticNs1368.core_arithmetic_prop_lem_8 (n : ℤ) (m : ℕ) : 6 * ∑ l ∈ Finset.range (m + 1),
    ((l : ℤ) + n * (matrix_linear_eq_lem_8260 (m - l) - l + 1)) * (matrix_linear_eq_lem_8260 (m - l) + n * (l - matrix_linear_eq_lem_8260 (m - l) + 1)) =
      -(((m + 1) ^ 3 - (m + 1)) * matrixLinearDef_210 n) := by
  have gen : ∀ (a b : ℤ) (r : ℕ), 6 * ∑ l ∈ Finset.range r, ((l : ℤ) + a) * (l + b) =
      (r - 1) * r * (2 * r - 1) + 3 * (a + b) * r * (r - 1) + 6 * a * b * r := fun a b r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [Finset.sum_congr rfl (g := fun l : ℕ => ((l : ℤ) + -(n * m)) * (l + (n * (m + 2) - m - 1))) fun l hl => by
    rw [show matrix_linear_eq_lem_8260 (m - l) = l - m - 1 by have := Finset.mem_range.1 hl; rw [matrix_linear_eq_lem_8260]; omega]
    ring, gen, matrixLinearDef_210]
  push_cast
  ring

theorem wittDef_62 : IsMatrixLinearEqPred1258 := by
  intro matrixLinearDef_486 co k A B _ _ _ Y s n T T' α α' hs h h'
  obtain ⟨D, N, b⟩ := h.zmod_eq_of_measurable_lem_2
  obtain ⟨D', N', b'⟩ := h'.zmod_eq_of_measurable_lem_2
  obtain ⟨E, M, hE⟩ : ∃ (E : Finset B) (M : ℕ), ∀ β (m : ℕ), β ∉ E ∨ M < m → ((m : k) ^ 3 - m) * α β (1 - m) = 0 ∧
      ((m : k) ^ 3 - m) * α' β (1 - m) = 0 ∧ (M < m → α β (1 - m) = 0 ∧ α' β (1 - m) = 0) := by
    refine ⟨(h.fin.toFinset ∪ h'.fin.toFinset).image Prod.fst, (h.fin.toFinset ∪ h'.fin.toFinset).sup Prod.snd + 2,
      fun β m c => ?_⟩
    rcases m with _ | _ | m
    · simp
    · simp
    have : (β, m) ∉ h.fin.toFinset ∪ h'.fin.toFinset := fun e => c.elim (· (Finset.mem_image_of_mem _ e)) fun c => by
      have := Finset.le_sup (f := Prod.snd) e
      omega
    rw [show (1 : ℤ) - (m + 1 + 1 : ℕ) = matrix_linear_eq_lem_8260 m by rw [matrix_linear_eq_lem_8260]; omega]
    have z : α β (matrix_linear_eq_lem_8260 m) = 0 ∧ α' β (matrix_linear_eq_lem_8260 m) = 0 := by simpa using this
    simp [z]
  rw [(co k A B Y s T T' (D ∪ D' ∪ E) (N + N' + M) hs
    (((matrixLinearDef_486 k A B Y).2.2 _ _ _ b).1 _ _ (fun x hx => by simp [hx]) (by omega))
    (((matrixLinearDef_486 k A B Y).2.2 _ _ _ b').1 _ _ (fun x hx => by simp [hx]) (by omega))).2, IsAbsPropPred42,
    finsum_eq_sum_of_support_subset (s := (D ∪ D' ∪ E) ×ˢ Finset.range (M + 1)) _ fun x hx => by
      by_contra c
      obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := hE x.1 x.2 (by simp at c; by_contra! e; exact absurd (c.2.2 e.1) (by omega))
      exact Function.mem_support.1 hx (by rw [mul_sub, ← mul_assoc, ← mul_assoc, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38]; simp), Finset.sum_product, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := sum_mem_lem_950 (fun m => α' β (1 - m) * α β (1 + m) - α β (1 - m) * α' β (1 + m))
    (fun j l => ((((l : ℤ) + n * (matrix_linear_eq_lem_8260 j - l + 1)) * (matrix_linear_eq_lem_8260 j + n * (l - matrix_linear_eq_lem_8260 j + 1)) : ℤ) : k)) (N + N' + M) M (by omega)
    fun m hm => by simp [(hE β m (Or.inr hm)).2.2 hm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_, this, Finset.sum_range_succ', mul_add,
    Finset.mul_sum, Finset.mul_sum]
  · simp only [Nat.cast_zero, zero_pow three_ne_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e := congrArg (Int.cast : ℤ → k) (CoreArithmeticNs1368.core_arithmetic_prop_lem_8 n m)
    rw [Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at e
    rw [← mul_assoc, e]
    push_cast
    ring
  · rw [h.entry, h.entry, h'.entry, h'.entry, show 1 - ((l : ℤ) - matrix_linear_eq_lem_8260 j) = matrix_linear_eq_lem_8260 j - l + 1 by ring, add_comm 1]
    push_cast
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
