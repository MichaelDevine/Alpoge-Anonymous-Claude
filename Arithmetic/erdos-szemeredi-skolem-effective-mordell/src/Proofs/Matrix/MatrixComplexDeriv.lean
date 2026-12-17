import Proofs.Matrix.MatrixDetComplex2
import Proofs.Matrix.MatrixComplexNormEqZero3
import Proofs.Matrix.MatrixComplexDeriv13

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem of_option_lem_38 (t : Option (auxDef_8359 g)) : AuxNs4801 (complexDef_536 t) := by
  cases t with
  | none => exact complex_of_option_lem_3 (none : Option (Fin g))
  | some p =>
    intro x
    have h := of_matrix_complex_lem_135 (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [complexDef_536, single_mulVec, aux_sym_822, dotProduct, Function.update_apply] using h

theorem sum_of_option_lem_2 (a : V (Fin g)) (t : Option (auxDef_8359 g)) : matrixComplexOptionDef_13 Ω a t =
    ∑' l, (t.elim 1 fun p => aux_sym_4232 a l p.1.1 * aux_sym_4232 a l p.1.2) * term Ω a l := by
  rw [matrixComplexOptionDef_13, sum_eq_of_complex_lem_68]
  refine tsum_congr fun l => ?_
  cases t <;> simp [complexDef_536, aux_sym_4232]

theorem aux_eq_lem_4925 (h : Ω.IsSymm) (a : V (Fin g)) : matrixComplexOptionDef_13 Ω a none = aux_sym_4578 Ω a := by
  rw [sum_of_option_lem_2, ← aux_eq_lem_12187 h, aux_sym_2515]
  rfl

theorem eq_of_option_lem_80 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (t : Option (auxDef_8359 g)) :
    matrixComplexOptionDef_13 Ω (a + aux_sym_5846 l) t = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) * matrixComplexOptionDef_13 Ω a t := by
  rw [sum_of_option_lem_2, sum_of_option_lem_2, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => aux_sym_4232 a n p.1.1 * aux_sym_4232 a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : aux_sym_4232 (a + aux_sym_5846 l) n = aux_sym_4232 a (n + l.1) := by
    funext i; simp [aux_sym_4232, aux_sym_5846]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + aux_sym_5846 l).1 i) ⬝ᵥ aux_sym_822 (a + aux_sym_5846 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (aux_sym_5846 l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, aux_sym_822, aux_sym_5846, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← eq_of_complex_lem_376, ← add_assoc, eq_of_complex_lem_376 _ (2 * _),
    aux_eq_lem_6007, mul_one, add_left_comm]

theorem norm_le_of_option_lem_2 {R : ℕ} (hR : R ≠ 0) (h : AuxNs734 (1 / R) Ω) (a : V (Fin g))
    (t : Option (auxDef_8359 g)) : ‖matrixComplexOptionDef_13 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : AuxNs4698 R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, matrixComplexDef_105] using h1
  have h2 := k.norm_le_lem_176 (of_option_lem_38 t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [matrixComplexOptionDef_13] using h2

theorem aux_eq_lem_14490 (b : aux_sym_6119 (Fin g) M) : complexDef_561 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [complexDef_561, ex, ← exp_nat_mul, ← aux_eq_lem_6007 (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)), ex]
  congr 1
  simp only [dotProduct, aux_sym_822, aux_sym_283]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem aux_eq_lem_11120 (b : aux_sym_6119 (Fin g) M) :
    matrixComplexDef_138 M Ω b = complexDef_561 b * aux_sym_3864 Ω (aux_sym_283 b) none := by
  rw [aux_sym_2515, matrixComplexDef_138, aux_sym_3667, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = aux_sym_4232 (aux_sym_283 b) l := by
    funext j; simp [aux_sym_4232, aux_sym_283]
  simp only [e]
  rw [Option.elim_none, one_mul, complexDef_561, term, ← eq_of_complex_lem_376, ex, mul_add, mul_add, add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, aux_sym_4232, aux_sym_822, aux_sym_283, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem aux_eq_lem_6215 (h : Ω.IsSymm) (b : aux_sym_6119 (Fin g) M) :
    matrixComplexDef_138 M Ω b = complexDef_561 b * aux_sym_4578 Ω (aux_sym_283 b) := by
  rw [aux_eq_lem_11120, aux_eq_lem_12187 h]

private theorem aux_lem_25661 (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) (p : auxDef_8359 g) :
    matrixComplexDerivDef_16 M Ω b p = complexDef_561 b * matrixComplexOptionDef_13 Ω (aux_sym_283 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ matrixComplexDef_129 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [matrixComplexDef_129, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((complex_deriv_of_matrix_lem_32 h.2 (matrixComplexDef_129 p) (aux_sym_283 b)).const_mul (complexDef_561 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [matrixComplexDerivDef_16, aux_eq_lem_11120, h1, sum_of_option_lem_2, Option.elim_some]
  field_simp

theorem aux_eq_lem_4962 (h : aux_sym_4990 Ω) (f : Frame g M) :
    auxDef_8630 M Ω f = (∏ i, complexDef_561 (f i)) * matrixDetComplexDef_22 Ω fun i => aux_sym_283 (f i) := by
  rw [auxDef_8630, matrixDetComplexDef_22, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [aux_eq_lem_6215 h.1, aux_eq_lem_4925 h.1]
  | some p => simp [aux_lem_25661 h]

end AuxNs4304
