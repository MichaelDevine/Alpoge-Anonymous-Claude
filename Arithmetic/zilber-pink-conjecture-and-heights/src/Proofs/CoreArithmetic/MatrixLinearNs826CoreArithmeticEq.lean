import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.PolynomialRings.MatrixLinearNs826Sum606

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs826
open Matrix Complex MatrixLinearNs2372

variable {g r : ℕ}

theorem core_arithmetic_eq_lem_23670 (M : ℕ) (k : tensorLiouvilleDef_74 g r M) : IsNormSumExistsPred2 M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [sumDef_606, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [sumDef_606]
        · simp only [sumDef_606, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem core_arithmetic_eq_lem_8478 {c : ℝ} {T : ArtinGaloisNs1088 (g + r)} (h : IsSubmoduleMatrixAbsLePred c T) : MatrixLinearNs1060 c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, core_arithmetic_eq_lem_23628, h7⟩ := h
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im) a j| ≤ 1 := fun a j => by
    simpa [polynomial_rings_eq_lem_2610] using core_arithmetic_eq_lem_23628 (.inr a) j
  have matrix_linear_le_lem_2338 : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(submoduleDef_176 T a j).re| ≤ 1 + g := fun a j => by
    have mvpoly_poly_eq_lem_1986 : |(submoduleDef_176 T a j).re - ∑ b, (tau_2 T a b).re * (((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im) b j| ≤ 1 :=
      core_arithmetic_eq_lem_23628 (.inl a) j
    have polynomial_rings_eq_lem_4406 := abs_le.1 (matrix_linear_le_lem_2338 _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at mvpoly_poly_eq_lem_1986 ⊢
    constructor <;> linarith [mvpoly_poly_eq_lem_1986.1, mvpoly_poly_eq_lem_1986.2, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_4406.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (matrixLinearDef_1370 T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, polynomial_rings_eq_lem_2610 T (.inr a) i * (submoduleDef_176 T a j).re + ∑ a, polynomial_rings_eq_lem_2610 T (.inr a) j * (submoduleDef_176 T a i).re) := by
          simp [matrixLinearDef_1370, matrixMatrixDef_14, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have mvpoly_poly_eq_lem_1986 := abs_le.1 (h7 i j)
        have polynomial_rings_eq_lem_4406 := abs_le.1 (matrix_linear_le_lem_2338 _ _ _ (fun a => core_arithmetic_eq_lem_23628 (.inr a) i) fun a => hz a j)
        have polynomial_rings_eq_lem_3516 := abs_le.1 (matrix_linear_le_lem_2338 _ _ _ (fun a => core_arithmetic_eq_lem_23628 (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [mvpoly_poly_eq_lem_1986.1, mvpoly_poly_eq_lem_1986.2, polynomial_rings_eq_lem_4406.1, polynomial_rings_eq_lem_4406.2, polynomial_rings_eq_lem_3516.1, polynomial_rings_eq_lem_3516.2]
  · have := mul_nonsing_inv_cancel_left ((tau_2 T).map im) ((submoduleDef_176 T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem core_arithmetic_eq_lem_13034 (h0 : MatrixLinearNs2372.Count2.IsMvpolyPolyAbsExistsPred20) (hch : MatrixLinearNs2372.Count2.IsPolynomialRingsExistsPred436) (ha : MatrixLinearNs2372.Count2.IsNormSumProdLtPred) : IsMvpolyPolyTotDegExistsPred12 := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := abs_prop_lem_62 h0 hch ha M hM δ ι L κ β (co M) (core_arithmetic_eq_lem_23670 M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨core_arithmetic_eq_lem_8478 (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := polynomial_rings_prop_of_sum_lem_18 hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690, -⟩ := (hS p hp).1.2.1
  refine MatrixLinearNs2372.Count2.matrix_linear_prop_of_matrix_norm_lem_2 (τ := tau_2 p) (mul_pos hc hc) (fun m => le_trans ?_ (polynomial_rings_exists_lem_690 m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (polynomial_rings_eq_lem_4406 a) (sq_nonneg _)) hc.le

end OptimalSubvarieties.MatrixLinearNs826
