import Proofs.MatrixLinear.CoreArithmeticNs2522ExpAbsSumPart2
import Proofs.MatrixLinear.AbelianHeightsSiegel
import Proofs.MatrixLinear.CoreArithmeticNs2522DetMatrix

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ}

def matrixDef_804 (t : Option (matrixDef_580 g)) (x : Fin g → ℝ) : ℂ :=
  t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def matrixMatrixDef_232 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : MatrixStruct42 (Fin g))
    (t : Option (matrixDef_580 g)) : ℂ :=
  matrixMatrixDef_18 Ω a (matrixDef_804 t)

noncomputable def detMatrixDef_2 (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (matrixDef_580 g) →
    MatrixStruct42 (Fin g)) : ℂ :=
  (of fun s t => matrixMatrixDef_232 Ω (A s) t).det

noncomputable def coreArithmeticDef_2526 (b : CoreArithmeticStruct10 (Fin g) M) : ℂ :=
  wittSubspaceDef_304 (matrixDef_856 (matrixDef_680 b).1 ⬝ᵥ matrixDef_856 (matrixDef_680 b).2)

@[ext] structure CoreArithmeticNs160 (g M : ℕ) where
  map : CoreArithmeticStruct10 (Fin g) M → CoreArithmeticStruct10 (Fin g) M
  phase : CoreArithmeticStruct10 (Fin g) M → ℂ
  surjective : Function.Surjective map
  combinatorics_graph_eq_lem_258 : ∀ b, phase b ^ (4 * M ^ 2) = 1
  IsAbsExistsPred210 : ∀ χ, PolynomialRingsNs452 χ → PolynomialRingsNs452 (map ∘ χ)

namespace CoreArithmeticNs160

variable (s : CoreArithmeticNs160 g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticStruct10 (Fin g) M) : ℂ :=
  s.phase b * matrixDef_668 M Ω (s.map b)

noncomputable def sum_eq_lem_32 (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * matrixDetMatrixDef_8 M Ω (s.map ∘ f)) ^ 4

def CoreArithmeticNs3616 (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ matrixDef_668 M Ω = c • s.null W ∧
  (fun f => matrixDetMatrixDef_8 M Ω f ^ 4) = c ^ (4 * abelianHeightsDef_282 g) • s.sum_eq_lem_32 W

def CoreArithmeticNs44 : Prop :=
  (∀ Ω, ComplexAnalyticNs12 Ω → ∃ W, ComplexAnalyticNs12 W ∧ s.CoreArithmeticNs3616 Ω W) ∧ ∀ W, ComplexAnalyticNs12 W → ∃ Ω,
  ComplexAnalyticNs12 Ω ∧ s.CoreArithmeticNs3616 Ω W

end CoreArithmeticNs160

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem abs_eq_lem_1052 (t : Option (matrixDef_580 g)) : ConvexMeasureNs1542 (matrixDef_804 t) := by
  cases t with
  | none => exact abs_sum_le_lem_190 (none : Option (Fin g))
  | some p =>
    intro x
    have h := abs_sum_le_of_matrix_norm_lem (D := single p.1.1 p.1.2 (1 : ℂ)) (fun i j => by
      rw [single_apply]
      split_ifs <;> simp) x
    simpa [matrixDef_804, single_mulVec, matrixDef_856, dotProduct, Function.update_apply] using h

theorem sum_eq_lem_1056 (a : MatrixStruct42 (Fin g)) (t : Option (matrixDef_580 g)) : matrixMatrixDef_232 Ω a t =
    ∑' l, (t.elim 1 fun p => IsIdealCardAbsExistsPred a l p.1.1 * IsIdealCardAbsExistsPred a l p.1.2) * term Ω a l := by
  rw [matrixMatrixDef_232, combinatorics_graph_eq_of_sum_lem_50]
  refine tsum_congr fun l => ?_
  cases t <;> simp [matrixDef_804, IsIdealCardAbsExistsPred]

theorem core_arithmetic_eq_lem_7624 (h : Ω.IsSymm) (a : MatrixStruct42 (Fin g)) :
    matrixMatrixDef_232 Ω a none = matrixDef_518 Ω a := by
  rw [sum_eq_lem_1056, ← witt_subspace_eq_lem_2744 h, sum_eq_lem_1990]
  rfl

theorem core_arithmetic_eq_lem_5892 (a : MatrixStruct42 (Fin g)) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) (t : Option (matrixDef_580 g)) :
    matrixMatrixDef_232 Ω (a + wittSubspaceDef_170 l) t = wittSubspaceDef_304 ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 a
      (wittSubspaceDef_170 l)) * matrixMatrixDef_232 Ω a t := by
  rw [sum_eq_lem_1056, sum_eq_lem_1056, ← (Equiv.addRight l.1).tsum_eq (fun n =>
    (t.elim 1 fun p => IsIdealCardAbsExistsPred a n p.1.1 * IsIdealCardAbsExistsPred a n p.1.2) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : IsIdealCardAbsExistsPred (a + wittSubspaceDef_170 l) n = IsIdealCardAbsExistsPred a (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, wittSubspaceDef_170]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + wittSubspaceDef_170 l).1 i) ⬝ᵥ matrixDef_856
    (a + wittSubspaceDef_170 l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + wittSubspaceDef_82 a (wittSubspaceDef_170 l)) + (fun i =>
        2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ matrixDef_856 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, wittSubspaceDef_82, matrixDef_856, wittSubspaceDef_170, Prod.fst_add, Prod.snd_add,
      Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← matrix_linear_eq_lem_13108, ← add_assoc,
    matrix_linear_eq_lem_13108 _ (2 * _),
    sum_prod_mem_lem_124, mul_one, add_left_comm]

theorem norm_le_lem_460 {R : ℕ} (hR : R ≠ 0) (h : MatrixLinearNs242 (1 / R) Ω) (a : MatrixStruct42 (Fin g))
    (t : Option (matrixDef_580 g)) : ‖matrixMatrixDef_232 Ω a t‖ ≤ 12 ^ (R * g) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have k : WittSubspaceWeightNs2 R Ω := fun x => by
    have h1 := h x
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hR'] at h1
    simpa [dotProduct, sq, matrixMatrixDef_162] using h1
  have h2 := k.exp_norm_abs_le_lem_20 (abs_eq_lem_1052 t) a (m := 0) fun l =>
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans (h _)
  simpa [matrixMatrixDef_232] using h2

theorem abs_ne_zero_lem_282 (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ^ (2 * M ^ 2) = 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [coreArithmeticDef_2526, wittSubspaceDef_304, ← exp_nat_mul, ← sum_prod_mem_lem_124 (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)),
    wittSubspaceDef_304]
  congr 1
  simp only [dotProduct, matrixDef_856, matrixDef_680]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

private theorem core_arithmetic_eq_lem_18062 (b : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_668 M Ω b = coreArithmeticDef_2526 b * matrixSumMatrixDef_26 Ω (matrixDef_680 b) none := by
  rw [sum_eq_lem_1990, matrixDef_668, matrixDef_362, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (l j : ℂ) + ((b.1 j : ℕ) : ℂ) / M) = IsIdealCardAbsExistsPred (matrixDef_680 b) l := by
    funext j; simp [IsIdealCardAbsExistsPred, matrixDef_680]
  simp only [e]
  rw [Option.elim_none, one_mul, coreArithmeticDef_2526, term, ← matrix_linear_eq_lem_13108, wittSubspaceDef_304, mul_add, mul_add,
    add_left_comm, ← mul_add,
    mul_assoc 2, mul_right_comm 2, mul_comm _ (Real.pi * I : ℂ)]
  congr 3
  simp only [dotProduct, IsIdealCardAbsExistsPred, matrixDef_856, matrixDef_680, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; simp; ring

theorem core_arithmetic_eq_lem_9660 (h : Ω.IsSymm) (b : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_668 M Ω b = coreArithmeticDef_2526 b * matrixDef_518 Ω (matrixDef_680 b) := by
  rw [core_arithmetic_eq_lem_18062, witt_subspace_eq_lem_2744 h]

private theorem core_arithmetic_eq_lem_19788 (h : ComplexAnalyticNs12 Ω) (b : CoreArithmeticStruct10 (Fin g) M)
    (p : matrixDef_580 g) :
    matrixDef_464 M Ω b p = coreArithmeticDef_2526 b * matrixMatrixDef_232 Ω (matrixDef_680 b) (some p) := by
  have e : ∀ x : Fin g → ℂ, x ⬝ᵥ matrixDef_632 p *ᵥ x = 2 * (x p.1.1 * x p.1.2) := fun x => by
    simp [matrixDef_632, add_mulVec, single_mulVec, dotProduct, Function.update_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h1 := ((has_deriv_sum_eq_of_matrix_lem_6 h.2 (matrixDef_632 p) (matrixDef_680 b)).const_mul
    (coreArithmeticDef_2526 b)).deriv
  simp only [e, mul_assoc (2 : ℂ), tsum_mul_left] at h1
  have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [matrixDef_464, core_arithmetic_eq_lem_18062, h1, sum_eq_lem_1056,
    Option.elim_some]
  field_simp

theorem prod_eq_lem_154 (h : ComplexAnalyticNs12 Ω) (f : Frame g M) :
    matrixDetMatrixDef_8 M Ω f = (∏ i, coreArithmeticDef_2526 (f i)) * detMatrixDef_2 Ω fun i =>
      matrixDef_680 (f i) := by
  rw [matrixDetMatrixDef_8, detMatrixDef_2, ← det_mul_column]
  congr 1
  ext s t
  cases t with
  | none => simp [core_arithmetic_eq_lem_9660 h.1, core_arithmetic_eq_lem_7624 h.1]
  | some p => simp [core_arithmetic_eq_lem_19788 h]

end CoreArithmeticNs2522

end
