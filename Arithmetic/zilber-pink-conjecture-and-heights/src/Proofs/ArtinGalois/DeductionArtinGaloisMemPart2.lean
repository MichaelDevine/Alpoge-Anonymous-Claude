import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem artin_galois_mem_of_ideal_prime_lem_12 (p : Ideal (𝓞 K)) [p.IsPrime] (k : ℕ) (a : Kˣ) :
    a ∈ IsAbsIdealExistsPred K p k ↔
      ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (a : K) * (y : K) = (x : K) ∧ x - y ∈ p ^ k := by
  unfold IsAbsIdealExistsPred
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one =>
      refine ⟨1, 1, ?_, ?_, by simp, by simp⟩ <;>
        exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    | mul a b _ _ iha ihb =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      obtain ⟨x', y', hx', hy', matrix_linear_eq_zero_lem_1192, hm'⟩ := ihb
      refine ⟨x * x', y * y', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hx hx',
        fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hy hy', ?_, ?_⟩
      · calc ((a * b : Kˣ) : K) * ((y * y' : 𝓞 K) : K) = ((a : K) * (y : K)) * ((b : K) * (y' : K)) := by
              push_cast; ring
          _ = ((x * x' : 𝓞 K) : K) := by rw [he, matrix_linear_eq_zero_lem_1192]; push_cast; ring
      · have e : x * x' - y * y' = x * (x' - y') + y' * (x - y) := by ring
        rw [e]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm') (Ideal.mul_mem_left _ _ hm)
    | inv a _ iha =>
      obtain ⟨x, y, hx, hy, he, hm⟩ := iha
      refine ⟨y, x, hy, hx, ?_, ?_⟩
      · rw [← he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ a.ne_zero, one_mul]
      · have := neg_mem hm
        rwa [neg_sub] at this
  · intro h
    exact Subgroup.subset_closure h

theorem artin_galois_le_of_ideal_prime_lem_6 (p : Ideal (𝓞 K)) [p.IsPrime] {k k' : ℕ} (h : k ≤ k') :
    IsAbsIdealExistsPred K p k' ≤ IsAbsIdealExistsPred K p k := by
  unfold IsAbsIdealExistsPred
  apply Subgroup.closure_mono
  rintro a ⟨x, y, hx, hy, he, hm⟩
  exact ⟨x, y, hx, hy, he, Ideal.pow_le_pow_right h hm⟩

theorem artin_galois_iff_lem_720 (a : Kˣ) :
    a ∈ IsIdealAbsLtPred K M ↔ ∀ v ∈ IsInfPlaceIdealExistsPred K M, 0 < embedding_of_isReal v.2 (a : K) := by
  unfold IsIdealAbsLtPred
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact hx
    | one => intro v _; simp
    | mul a b _ _ iha ihb =>
      intro v core_arithmetic_eq_lem_15176
      rw [Units.val_mul, map_mul]
      exact mul_pos (iha v core_arithmetic_eq_lem_15176) (ihb v core_arithmetic_eq_lem_15176)
    | inv a _ iha =>
      intro v core_arithmetic_eq_lem_15176
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_pos.mpr (iha v core_arithmetic_eq_lem_15176)
  · intro h
    exact Subgroup.subset_closure h

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
