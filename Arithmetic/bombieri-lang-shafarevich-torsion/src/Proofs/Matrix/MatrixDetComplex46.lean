import Proofs.Matrix.MatrixDetLinearMapEq15
import Proofs.Matrix.MatrixDetZmodEq3
import Proofs.Matrix.MatrixComplexNormEqZero

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem AuxNs57.aux_sym_5808 (s : AuxNs57 Ω W) (h : aux_sym_4990 Ω) : aux_sym_4990 W := by
  cases s with
  | translate S hS => exact of_matrix_lem_150 h hS
  | rotate U hU => exact of_matrix_det_lem_65 h hU
  | invert i => exact aux_lem_24135 h i

theorem norm_eq_of_matrix_lem_2 (h : aux_sym_4990 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm) (c : V ν) :
    ∃ a, ‖aux_sym_4578 (Ω + S.map (↑)) c‖ = ‖aux_sym_4578 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_complex_exists_lem_6 hS
  obtain ⟨a, ha⟩ := (hT Ω h).aux_lem_26260 c
  exact ⟨a, by simp [ha]⟩

theorem norm_eq_of_matrix_det_lem_3 (h : aux_sym_4990 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det) (c : V ν) :
    ∃ a, ‖aux_sym_4578 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖aux_sym_4578 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_complex_exists_of_det_lem hU
  obtain ⟨a, ha⟩ := (hT Ω h).aux_lem_26260 c
  exact ⟨a, by simp [ha]⟩

theorem norm_eq_lem_69 (h : aux_sym_4990 Ω) (i : ν) (c : V ν) :
    ∃ a, ‖aux_sym_4578 (matrixComplexDef_99 i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖aux_sym_4578 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (complex_lem_171 h i).aux_lem_26260 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using aux_lt_lem_291 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc, mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end AuxNs4304
