module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart4
public import Foundations.TensorSpectrum.Sum8Part2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028BitonicCompareSwap

@[expose] public section

namespace TensorSpectrum
open Finset

variable {k : ℕ}
lemma matrix_linear_eq_zero_lem_1342 (x y : BitHypercube k) : ∑ t, walshHadamardMatrix ℝ k x t * walshHadamardMatrix ℝ k y t = propIndicator (x = y) * 2 ^ k := by
  rw [← sum_eq_lem_2300 two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [core_arithmetic_eq_lem_20110 t y]; field_simp
lemma sum_exists_lem_300 (x : BitHypercube k) : walshHadamardMatrix ℝ k 0 x = 1 := by
  simp [walshHadamardMatrix]
lemma card_prod_ne_zero_lem (f : BitHypercube k → ℝ) : ∃ c : BitHypercube k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * walshHadamardMatrix ℝ k v ξ), by
    rw [sum_mul]; simp [core_arithmetic_eq_lem_20110 _ 0, sum_exists_lem_300], fun u => ?_⟩
  rw [← sum_exists_lem_338 u f]
  simp only [← sum_eq_lem_2300 (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : BitHypercube k → ℝ) (g : BitHypercube k) :
    ∑ u, (∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ u) * (∑ ξ, c ξ * walshHadamardMatrix ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * walshHadamardMatrix ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * walshHadamardMatrix ℝ k ξ u * (c η * (walshHadamardMatrix ℝ k η u * walshHadamardMatrix ℝ k η g)) =
      propIndicator (ξ = η) * (2 ^ k * (c ξ * c η * walshHadamardMatrix ℝ k η g)) := by
    rw [← mul_assoc, ← matrix_linear_eq_zero_lem_1342, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, core_arithmetic_exists_lem_736]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, sum_eq_lem_2570]; ring

lemma complex_analytic_eq_lem_98 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → BitHypercube k, ∀ ξ ≠ 0,
    2 * ∑ p, walshHadamardMatrix ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ BitHypercube a × BitHypercube a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : BitHypercube a → BitHypercube a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : BitHypercube a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : walshHadamardMatrix ℝ k ξ (fun t => u (e t).1 * v (e t).2) = walshHadamardMatrix ℝ a (w u) v := by
    simp only [walshHadamardMatrix, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm, mul_assoc]
  have hp u : propIndicator (w u = 0) + propIndicator (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (propIndicator (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (propIndicator (w (u + δ) = 0) : ℝ))
      (fun u => propIndicator (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (propIndicator (w u = 0) + propIndicator (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : BitHypercube a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => walshHadamardMatrix ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have core_arithmetic_eq_lem_15176 u : ∑ v, walshHadamardMatrix ℝ a (w u) v = propIndicator (w u = 0) * 2 ^ a := by simpa [sum_exists_lem_300] using matrix_linear_eq_zero_lem_1342 (w u) 0
  simp only [hg, core_arithmetic_eq_lem_15176, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end TensorSpectrum
