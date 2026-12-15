module
public import Proofs.PolynomialRings.MatrixLinearNs370PolynomialRingsEqPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMatrix2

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
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [absZmodDef_4]

private theorem sum_zmod_eq_lem_22 {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem sum_zmod_eq_lem_46 (f : CoreArithmeticNs12 p → ℝ) : ∑ x, ∑ t, f (absZmodDef_4 x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, sum_zmod_eq_lem_22, absZmodDef_4,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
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
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [matrixDef_10, Matrix.det_fin_three]

theorem matrix_eq_of_zmod_lem_14 (x : CoreArithmeticNs62 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (matrixDetDef_20 K (absZmodDef_4 x t) 0) (matrixDef_10 K x) =
    ![c * matrixDef_26 (linear_recurrence_le_lem p t) 0 0, c * matrixDef_26 (linear_recurrence_le_lem p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [absZmodDef_4, matrixDetDef_20, matrixZmodZmodDef_8, matrixDef_10, matrixDef_26, linear_recurrence_le_lem, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [absZmodDef_4, matrixDetDef_20, matrixZmodZmodDef_8, matrixDef_10, matrixDef_26, linear_recurrence_le_lem, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem matrix_exists_lem_256 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem matrix_exists_lem_66 (x y : CoreArithmeticNs62 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (matrixDef_10 K x) 2 = 1 ∧ Matrix.vecMul l (matrixDef_10 K y) 2 = 0 := by
  apply matrix_exists_lem_256
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [matrixDef_10]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [matrixDef_10, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [matrixDef_10]⟩, ⟨0, 2, by simp [matrixDef_10]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [matrixDef_10]⟩, ⟨0, 2, by simp [matrixDef_10]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [matrixDef_10, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [matrixDef_10, inj.eq_iff, Ne.symm ha]⟩

theorem sum_le_lem_4 [Infinite K] {z : CoreArithmeticNs12 p → M.F} {R : ℕ} (hz : ∀ l, ConvexMeasureNs836 (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * ∑ l, polynomialRingsDef_558 (z l) R - p * ∑ l, matrixPrimeZmodDef (z l) R +
      ∑ x, matrixPrimeZmodDef (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p fun t => z (absZmodDef_4 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    matrixLinearDef_900 (⨅ l, matrixDef_664 (matrixDetDef_20 K l) (z l) R n : M.Sub (CombinatoricsGraphNs4 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (CoreArithmeticNs62 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := matrix_eq_of_card_lem_4 (H := matrixDef_10 K) (fun x => det_eq_lem_254 x) (fun x y h => matrix_exists_lem_66 x y h) q hn
  have loc := sum_le_of_matrix_inj_lem (M := M) (fun l => matrixDef_664 (matrixDetDef_20 K l) (z l) R n) absZmodDef_4 inj_abs_sum_lt_lem
    (fun x => IsMatrixMatrixEqPred2 (matrixDef_10 K x) q n) S hS (fun x t => sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (z (absZmodDef_4 x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := matrix_eq_of_zmod_lem_14 (K := K) x t
      exact matrix_linear_le_of_matrix_det_lem_50 (by rw [det_ne_zero_lem_108]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => sum_eq_of_zmod_lem_2 (fun t => hz (absZmodDef_4 x t)) le_rfl,
    Finset.sum_sub_distrib, sum_zmod_eq_lem_46 fun l => matrixPrimeZmodDef (z l) R] at loc
  have col : ∀ l, IsCoreArithmeticLePred112 (matrixDef_664 (matrixDetDef_20 K l) (z l) R n) = (n + 1) * polynomialRingsDef_558 (z l) R - matrixPrimeZmodDef (z l) R :=
    fun l => polynomial_rings_eq_of_matrix_det_lem_6 (matrix_det_abs_ne_zero_lem_4 l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold IsCoreArithmeticLePred112 at loc
  rw [card_eq_lem_38, card_eq_lem_268] at loc
  linarith

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
