import Proofs.CoreArithmetic.CoreArithmeticNs484CoreArithmeticLe
import Proofs.ComplexAnalytic.CMatrixAbsExists

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs2176
open MatrixLinearNs2372 CoreArithmeticNs1418 CoreArithmeticNs1418.CoreArithmeticNs484 Matrix Complex Finset
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym mvpolyPolySuppDef_10)
variable {g : ℕ}

theorem matrix_eq_lem_2478 {p : ArtinGaloisNs1088 g} (h : p.IsSymm) : sym (mvpolyPolySuppDef_10 p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => core_arithmetic_eq_lem_15258 _ l) fun l => (abs_exists_lem_256 _ i j).trans ((core_arithmetic_eq_lem_15258 _ l).trans (h.apply i j))

theorem core_arithmetic_eq_lem_348 (τ : complexAnalyticDef_90 g) (z : Fin g → ℂ) (w : ℂ) : sym (mvpoly_poly_le_of_submodule_lem τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  matrix_eq_lem_2478 (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact abs_exists_lem_256 _ _ _)

theorem artin_galois_eq_lem_6632 : CoreArithmeticNs2176 := by
  intro g τ z w α
  have e : sym (mvpoly_poly_le_of_submodule_lem τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (mvpoly_poly_le_of_submodule_lem τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (mvpoly_poly_le_of_submodule_lem τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (mvpoly_poly_le_of_submodule_lem τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [core_arithmetic_eq_lem_348, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ h1 h2 h3 h4 h5
  have u : CoreArithmeticNs466 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have sumDef_200 : ∀ i j, (sym τ i j).im = sumDef_444 ν d i j := fun i j => (congrFun₂ a7 i j).trans (matrix_eq_lem_1838 ν d i j)
  have core_arithmetic_le_lem_1694 : (sym τ).map im = of (sumDef_444 ν d) := Matrix.ext sumDef_200
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have mvpoly_poly_eq_lem_1986 : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (sumDef_444 ν d) *ᵥ α ≤ ∑ i, ∑ j, |polynomialRingsDef_766 τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, polynomialRingsDef_766, sumDef_200]
    exact (mul_le_of_le_one_left (by positivity) (mvpoly_poly_eq_lem_1986 i)).trans (mul_le_of_le_one_right (abs_nonneg _) (mvpoly_poly_eq_lem_1986 j))
  have S0 : 0 ≤ ∑ i, ∑ j, |polynomialRingsDef_766 τ i j| := by positivity
  have IsZmodEqPred32 : ∀ i, d i ≤ ∑ i, ∑ j, |polynomialRingsDef_766 τ i j| := fun i => (abs_le_lem_2082 u polynomial_rings_le_lem_1128 i).trans ((sumDef_200 i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |polynomialRingsDef_766 τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |polynomialRingsDef_766 τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, core_arithmetic_le_lem_1694]
    simp only [mulVec, dotProduct, of_apply, sumDef_444, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (sum_eq_lem_32 (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => abs_exists_lem_256 _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (abs_sum_le_lem_106 univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, polynomial_rings_le_lem_1128 _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [IsZmodEqPred32 i], polynomial_rings_le_lem_1056 _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, polynomial_rings_exists_lem_148 _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((matrix_eq_lem_1838 _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact sumDef_200 _ _

end ArtinGaloisNs298.C.CoreArithmeticNs2176
