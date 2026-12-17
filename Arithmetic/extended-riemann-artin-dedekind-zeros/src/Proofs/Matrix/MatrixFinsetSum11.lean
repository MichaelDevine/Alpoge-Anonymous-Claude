module

public import Proofs.Measure.MeasureGaloisNumberField155

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs5805.MatrixFinsetNs

theorem aux_lem_20232 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (AuxNs829.matrixDef_314 r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [AuxNs829.matrixDef_314]
  · intro i l hli
    simp [AuxNs829.matrixDef_314, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem aux_eq_lem_13610 {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (AuxNs829.matrixDef_314 r v).map (Int.cast : ℤ → R) = AuxNs829.matrixDef_314 r (v : R) := by
  ext i l
  simp [AuxNs829.matrixDef_314]

theorem aux_bijective_lem_56 {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (AuxNs829.aux_sym_8814 (r := r) s) := by
  have hs : Function.Surjective (AuxNs829.matrixDef_314 r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (aux_lem_20232 r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem aux_le_lem_1004 (r : ℕ) {v : ℤ} (aux_sym_6589 : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |AuxNs829.matrixDef_314 r v i l| ≤ 4 ^ r := by
  simp only [AuxNs829.matrixDef_314]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases aux_sym_5033 : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_5033))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_le_lem_459 (r : ℕ) {v : ℤ} (aux_sym_6589 : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|AuxNs829.matrixDef_314 r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|AuxNs829.matrixDef_314 r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast aux_le_lem_1004 r aux_sym_6589 i l
    _ = (r + 1) * 4 ^ r := by simp

end aux_sym_10207.AuxNs214.AuxNs5805.MatrixFinsetNs
