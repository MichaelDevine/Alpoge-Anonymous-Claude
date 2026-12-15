import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.KCoreArithmeticNs2252

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.E
open Matrix PureShimuraBounds PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 PureShimuraBounds.K.P Submodule

variable {s : Sc} {i j k R : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {q : ℚ}
theorem artinGaloisDef_934 {A : Matrix σ τ ℚ} (h : ∀ x y, PolynomialRingsNs410 (s.convex_measure_le_lem_54 j) (A x y)) : LinearRecurrenceNs138 ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
theorem polynomial_rings_exists_lem_10 (s : Sc) (n : ℕ) {j : ℕ} [h : PolynomialRingsNs782 ℚ s (fun _ : Unit => q) j] (l : j ≤ n := by first | decide | omega) : PolynomialRingsNs410 (s.convex_measure_le_lem_54 n) q :=
  (core_arithmetic_le_lem s n (h := h) l : IsArtinGaloisEqPred1018 ℚ _ q) ()
instance cont_measurable_matrix_eq_lem [DecidableEq σ] [CoreArithmeticNs1070 s (Fintype.card σ) k] {A : Matrix σ σ ℚ} [h : LinearRecurrenceNs138 ℚ s A i] : LinearRecurrenceNs138 ℚ s A⁻¹ (max k i + 7) := artinGaloisDef_934 fun x y => by
  have : LinearRecurrenceNs138 ℚ s (A.updateRow y (Pi.single x 1)) (i + 1) := artinGaloisDef_934 fun a b => by
    rw [updateRow_apply]
    split_ifs <;> exact polynomial_rings_exists_lem_10 s _
  have : LinearRecurrenceNs138 ℚ s A.det (max k i + 3) := ⟨core_arithmetic_le_lem s _⟩
  rw [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  exact polynomial_rings_exists_lem_10 s _
theorem poly_coeff_nat_deg_eq_lem (h : q.num.natAbs ≤ R) (h' : q.den ≤ R) : PolynomialRingsNs410 R q := by
  refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, fun e => ?_, ?_, fun i => ?_, by simp⟩
  · simpa [-map_natCast, -eq_intCast] using congrArg (Polynomial.coeff · 1) e
  · rw [Polynomial.natDegree_sub_C]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (q.pos.trans_le h'))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> rw [abs_le] <;> omega
variable (norm_le_lem_130 : IsNormAbsNeZeroPred)
include norm_le_lem_130
theorem core_arithmetic_prop_of_sum_lem_68 (h : PolynomialRingsNs410 R q) : q.den ≤ R ∧ |q.num| ≤ R := (norm_le_lem_130 R q (coeff_ne_zero_lem_18 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl
theorem abs_exists_lem_156 {z : ℤ} (h : PolynomialRingsNs410 R (z : ℚ)) : |z| ≤ R := (core_arithmetic_prop_of_sum_lem_68 norm_le_lem_130 h).2
theorem den (h : PolynomialRingsNs410 R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos (core_arithmetic_prop_of_sum_lem_68 norm_le_lem_130 h).1
  exact ⟨c * q.num, by rw [e]; push_cast; linear_combination -(c : ℚ) * q.den_mul_eq_num⟩
omit norm_le_lem_130
theorem core_arithmetic_le_lem_2860 (a b R : ℕ) : A a (A b R) = A (a + b) R := (Function.iterate_add_apply _ _ _ _).symm
theorem coeff_nat_deg_sum_iff_lem (w : IsPolynomialRingsEqPred908) (IsMvpolyPolyCoeffNeZeroPred : IsPolynomialRingsEqPred330) (B : ContainsSpecialLinear R) {β : Type} [MatrixLinearNs44 ℝ β] [CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (diff_deriv_eq_lem ℝ β) i] {S : β → Prop} (h : CoreArithmeticNs2824 IsArtinGaloisLePred46 (coreArithmeticDef_2880 B) (fun _ => S) i) {x : β} (m : S x)
    (c : {x | S x}.Countable) : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 B) x (i + 5) := by
  have := (w Unit β _ ((coreArithmeticDef_2880 B).abs_lt_lem_418 (i + 2)) (absDef _ _ _) (absDef _ _ _) (fun _ p => S p.2) (h.comp (Unit × β) Prod.snd _).up.h () () x m).2 c
  rw [show A 2 ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 (i + 2)) = (coreArithmeticDef_2880 B).convex_measure_le_lem_54 (i + 4) from (core_arithmetic_le_lem_2860 2 (i + 2) R).trans (congrArg (A · R) (by omega))] at this
  exact ⟨((coreArithmeticDef_2880 B).computable_eq_lem_30 (i + 4)).symm ▸ IsMvpolyPolyCoeffNeZeroPred.2.1 Unit β _ ((coreArithmeticDef_2880 B).abs_lt_lem_418 (i + 4)) (absDef _ _ _) (absDef _ _ _) () x (·.elim) this.1⟩
end MixedShimuraBounds.E
