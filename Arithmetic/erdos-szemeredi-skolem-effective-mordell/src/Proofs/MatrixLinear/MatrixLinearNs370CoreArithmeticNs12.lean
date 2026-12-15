module

public import Proofs.PolynomialRings.MatrixLinearNs370PolynomialRingsEq
public import Proofs.CoreArithmetic.MatrixLinearNs370SumMatrix2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev CoreArithmeticNs12 : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev CoreArithmeticNs62 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def absZmodDef_4 : CoreArithmeticNs62 p → OnePoint (ZMod p) → CoreArithmeticNs12 p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem inj_abs_sum_lt_lem (x : CoreArithmeticNs62 p) : Function.Injective (absZmodDef_4 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [absZmodDef_4]

theorem sum_zmod_eq_lem_46 (f : CoreArithmeticNs12 p → ℝ) : ∑ x, ∑ t, f (absZmodDef_4 x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, absZmodDef_4, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def matrixDetDef_20 (l : CoreArithmeticNs12 p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => matrixZmodZmodDef_8 p x.1 x.2

theorem matrix_det_abs_ne_zero_lem_4 (l : CoreArithmeticNs12 p) : (matrixDetDef_20 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [matrixDetDef_20]
  · induction j using OnePoint.rec <;> simp [matrixDetDef_20, matrixZmodZmodDef_8, Matrix.det_fin_three]

variable (K) in
def matrixDef_10 : CoreArithmeticNs62 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem det_eq_lem_254 (x : CoreArithmeticNs62 p) : (matrixDef_10 K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [matrixDef_10, Matrix.det_fin_three]
  · simp [matrixDef_10, Matrix.det_fin_three]

theorem matrix_eq_of_zmod_lem_14 (x : CoreArithmeticNs62 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (matrixDetDef_20 K (absZmodDef_4 x t) 0) (matrixDef_10 K x) =
    ![c * matrixDef_26 (linear_recurrence_le_lem p t) 0 0, c * matrixDef_26 (linear_recurrence_le_lem p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [matrixDetDef_20, absZmodDef_4, matrixDef_10, linear_recurrence_le_lem, matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [matrixDetDef_20, matrixZmodZmodDef_8, absZmodDef_4, matrixDef_10, linear_recurrence_le_lem, matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [matrixDetDef_20, matrixZmodZmodDef_8, absZmodDef_4, matrixDef_10, linear_recurrence_le_lem, matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [matrixDetDef_20, matrixZmodZmodDef_8, absZmodDef_4, matrixDef_10, linear_recurrence_le_lem, matrixDef_26, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem matrix_exists_lem_256 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem matrix_exists_lem_66 (x y : CoreArithmeticNs62 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (matrixDef_10 K x) 2 = 1 ∧ Matrix.vecMul l (matrixDef_10 K y) 2 = 0 := by
  refine matrix_exists_lem_256 ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [matrixDef_10]
  · induction j using OnePoint.rec <;> simp [matrixDef_10] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [matrixDef_10] at h₁ h₂
  · simp_all [matrixDef_10, Prod.ext_iff]

theorem sum_le_lem_4 [Infinite K] {z : CoreArithmeticNs12 p → M.F} {R : ℕ} (hz : ∀ l, ConvexMeasureNs836 (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * ∑ l, polynomialRingsDef_558 (z l) R - p * ∑ l, matrixPrimeZmodDef (z l) R +
      ∑ x, matrixPrimeZmodDef (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => z (absZmodDef_4 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    matrixLinearDef_900 (⨅ l, matrixDef_664 (matrixDetDef_20 K l) (z l) R n : M.Sub (CombinatoricsGraphNs4 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (CoreArithmeticNs62 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := matrix_eq_of_card_lem_4 (det_eq_lem_254 (K := K)) matrix_exists_lem_66 q hn
  have key := sum_le_of_matrix_inj_lem (fun l => matrixDef_664 (matrixDetDef_20 K l) (z l) R n) absZmodDef_4 inj_abs_sum_lt_lem
    (fun x => IsMatrixMatrixEqPred2 (matrixDef_10 K x) q n) S hS (fun x t => sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (z (absZmodDef_4 x t)) R q)
    fun x t => matrix_linear_le_of_matrix_det_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) (matrix_eq_of_zmod_lem_14 x t).choose_spec _ R q n
  have line : ∀ l, IsCoreArithmeticLePred112 (matrixDef_664 (matrixDetDef_20 K l) (z l) R n) = (n + 1) * polynomialRingsDef_558 (z l) R - matrixPrimeZmodDef (z l) R := fun l =>
    polynomial_rings_eq_of_matrix_det_lem_6 (matrix_det_abs_ne_zero_lem_4 l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => sum_eq_of_zmod_lem_2 (fun t => hz (absZmodDef_4 x t)) le_rfl, Finset.sum_sub_distrib,
    sum_zmod_eq_lem_46 fun l => matrixPrimeZmodDef (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, IsCoreArithmeticLePred112, card_eq_lem_38, card_eq_lem_268] at key
  linarith

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
