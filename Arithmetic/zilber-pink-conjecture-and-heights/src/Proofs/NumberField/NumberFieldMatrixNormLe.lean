module
public import Mathlib

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field

namespace NumberFieldMatrixNs7

theorem matrix_norm_le_lem {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (v : Fin k → ℝ) (i : Fin k) :
    |∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j| ≤ ‖v‖ / 10 := by
  calc |∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j|
      ≤ ∑ j, |(N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
    _ = (∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 / 10 * ‖v‖ := mul_le_mul_of_nonneg_right (hN i) (norm_nonneg _)
    _ = ‖v‖ / 10 := by ring

theorem aux_sym_6984 {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) (i : Fin k) :
    ∑ j, N i j * v j = v i + ∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j := by
  have h1 : ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j * v j = v i := by
    simp [Matrix.one_apply]
  simp only [sub_mul, Finset.sum_sub_distrib, h1]
  ring

theorem norm_le_of_matrix_sum_lem {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (v w : Fin k → ℝ)
    (aux_sym_6589 : ∀ i, ∑ j, N i j * v j = w i) (i : Fin k) : |v i - w i| ≤ ‖v‖ / 10 := by
  have h := matrix_norm_le_lem N hN v i
  have e := aux_sym_6984 N v i
  rw [aux_sym_6589 i] at e
  have : v i - w i = -∑ j, (N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) * v j := by linarith
  rw [this, abs_neg]
  exact h

theorem injective_of_matrix_lem {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) :
    Function.Injective N.mulVec := by
  intro v w hvw
  have h0 : N.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have aux_sym_10077 : ∀ i, ∑ j, N i j * (v - w) j = (0 : Fin k → ℝ) i := by
    intro i
    have := congrFun h0 i
    simpa [Matrix.mulVec, dotProduct] using this
  have hle : ‖v - w‖ ≤ ‖v - w‖ / 10 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have := norm_le_of_matrix_sum_lem N hN (v - w) 0 aux_sym_10077 i
    simpa [Real.norm_eq_abs] using this
  have hz : ‖v - w‖ = 0 := le_antisymm (by linarith [norm_nonneg (v - w)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)

theorem aux_lem_3257 {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ)
    (hN : ∀ i, ∑ j, |N i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j| ≤ 1 / 10) (b : Fin k → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, |b i| ≤ B) :
    ∃ c : Fin k → ℝ, (∀ i, ∑ j, N i j * c j = -b i + 2 * B) ∧ ∀ j, 0 ≤ c j ∧ c j ≤ 4 * B := by
  have hsurj : Function.Surjective N.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 (injective_of_matrix_lem N hN))
  obtain ⟨c, hc⟩ := hsurj (fun i => -b i + 2 * B)
  have aux_sym_10077 : ∀ i, ∑ j, N i j * c j = -b i + 2 * B := by
    intro i
    have := congrFun hc i
    simpa [Matrix.mulVec, dotProduct] using this
  have hd : ∀ i, |c i - (-b i + 2 * B)| ≤ ‖c‖ / 10 := norm_le_of_matrix_sum_lem N hN c _ aux_sym_10077
  have hnorm : ‖c‖ ≤ 10 * B / 3 := by
    have h1 : ‖c‖ ≤ 3 * B + ‖c‖ / 10 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      have hb := abs_le.1 (hB i)
      have hdi := abs_le.1 (hd i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨c, aux_sym_10077, fun j => ?_⟩
  have hb := abs_le.1 (hB j)
  have hdj := abs_le.1 (hd j)
  constructor <;> linarith
end NumberFieldMatrixNs7

end aux_sym_9833.Field
