module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart2
public import Foundations.TensorSpectrum.Sum8
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap

@[expose] public section

namespace TensorSpectrum
open Finset

variable {k : ℕ}
lemma matrix_linear_eq_zero_lem_1342 (x y : BitHypercube k) : ∑ t, walshHadamardMatrix ℝ k x t * walshHadamardMatrix ℝ k y t = propIndicator (x = y) * 2 ^ k := by
  rw [← sum_eq_lem_2300 two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [core_arithmetic_eq_lem_20110 t]; field_simp
lemma sum_exists_lem_300 (x : BitHypercube k) : walshHadamardMatrix ℝ k 0 x = 1 := by simp [walshHadamardMatrix]
lemma card_prod_ne_zero_lem (f : BitHypercube k → ℝ) : ∃ c : BitHypercube k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * walshHadamardMatrix ℝ k ξ v, by simp [sum_exists_lem_300, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, core_arithmetic_eq_lem_20110 _ u]
  rw [← sum_exists_lem_338 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [core_arithmetic_eq_lem_20110 _ v, matrix_linear_eq_zero_lem_1342]; field_simp
lemma conv (c : BitHypercube k → ℝ) (g : BitHypercube k) :
    ∑ u, (∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshHadamardMatrix ℝ k ξ g := by
  simp only [sum_mul_sum, core_arithmetic_exists_lem_736]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => propIndicator (ξ = η) * (2 ^ k * (c ξ * c η * walshHadamardMatrix ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← matrix_linear_eq_zero_lem_1342, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sum_eq_lem_2570, sq]

lemma complex_analytic_eq_lem_98 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BitHypercube k, ∀ ξ ≠ 0,
    2 * ∑ p, walshHadamardMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ BitHypercube a × BitHypercube a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : BitHypercube a → BitHypercube a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => walshHadamardMatrix ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => propIndicator (w u = 0) * 2 ^ a) fun u _ => by
      rw [← matrix_linear_eq_zero_lem_1342]
      refine sum_congr rfl fun v _ => ?_
      simp only [sum_exists_lem_300, mul_one]
      simp only [walshHadamardMatrix, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [core_arithmetic_eq_zero_lem_742 (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [core_arithmetic_eq_zero_lem_742 h0, tensor_liouville_eq_lem_104]; split_ifs <;> simp

end TensorSpectrum
