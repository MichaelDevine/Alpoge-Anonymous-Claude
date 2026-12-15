module

public import Proofs.CombinatoricsGraph.ArtinGaloisNs2666Zmod110

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.MatrixLinearNs1728

theorem matrix_det_lt_lem_12 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (ConvexMeasureNs188.matrixDef_820 r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [ConvexMeasureNs188.matrixDef_820]
  · intro i l hli
    simp [ConvexMeasureNs188.matrixDef_820, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem matrix_linear_eq_lem_11526 {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (ConvexMeasureNs188.matrixDef_820 r v).map (Int.cast : ℤ → R) = ConvexMeasureNs188.matrixDef_820 r (v : R) := by
  ext i l
  simp [ConvexMeasureNs188.matrixDef_820]

theorem bij_prop_lem_64 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ConvexMeasureNs188.sumDef_528 (r := r) s) := by
  have hs : Function.Surjective (ConvexMeasureNs188.matrixDef_820 r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (matrix_det_lt_lem_12 r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem abs_le_lem_248 (r : ℕ) {v : ℤ} (core_arithmetic_eq_lem_15176 : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |ConvexMeasureNs188.matrixDef_820 r v i l| ≤ 4 ^ r := by
  simp only [ConvexMeasureNs188.matrixDef_820]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases artin_galois_eq_lem_4524 : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le artin_galois_eq_lem_4524))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem abs_sum_le_lem_250 (r : ℕ) {v : ℤ} (core_arithmetic_eq_lem_15176 : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|ConvexMeasureNs188.matrixDef_820 r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|ConvexMeasureNs188.matrixDef_820 r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast abs_le_lem_248 r core_arithmetic_eq_lem_15176 i l
    _ = (r + 1) * 4 ^ r := by simp

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2666.MatrixLinearNs1728
