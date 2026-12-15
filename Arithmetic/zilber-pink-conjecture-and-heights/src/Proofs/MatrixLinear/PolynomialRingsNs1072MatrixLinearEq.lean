import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.PolynomialRings.PolynomialRingsNs1072TotDegLe
import Proofs.MatrixLinear.PolynomialRingsNs1072CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.MatrixLinearNs1450

theorem matrix_linear_eq_of_mvpoly_poly_lem {n : ℕ} {V : MatrixLinearNs1520 n} (p : IsPolynomialRingsEqPred490 n ℤ → Prop) (h : V ≤ Submodule.span ℚ (submoduleDef_248 '' {a | p a})) : ∃ (m : ℕ) (g : Fin m → IsPolynomialRingsEqPred490 n ℤ),
    m ≤ n ∧ (∀ l, p (g l)) ∧ LinearIndependent ℚ (fun l => submoduleDef_248 (g l)) ∧ V ≤ Submodule.span ℚ (Set.range fun l => submoduleDef_248 (g l)) := by
  obtain ⟨f, f1, f2, linear_recurrence_eq_lem_228⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (submoduleDef_248 '' {a | p a})
  choose g g1 g2 using f1
  obtain rfl : (fun l => submoduleDef_248 (g l)) = f := funext g2
  exact ⟨_, g, (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℚ), g1, linear_recurrence_eq_lem_228, h.trans f2.ge⟩

open Polynomial in
theorem abs_exists_lem_410 : IsCoreArithmeticEqPred358 := fun D => by
  obtain ⟨t₀, h0⟩ := MatrixLinearNs2232.polynomial_rings_eq_lem_3212 D
  obtain ⟨c₁, pj⟩ := matrix_linear_iff_of_submodule_lem_24 t₀
  obtain ⟨A, -, hA⟩ := ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_10708 (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ))
  obtain ⟨K, hK⟩ := exists_nat_ge A
  obtain ⟨c, H⟩ := polynomialRingsDef_2 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H
  refine ⟨c, fun V y B κ P h sp coeffDef_30 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace coeffDef_30 := coeffDef_30.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp coeffDef_30 ⊢
  obtain ⟨l, w, convexMeasureDef_642, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := pj V y Y h sp
  obtain ⟨m, g, mvpolyPolySumDef_62, g1, -, g2⟩ := matrix_linear_eq_of_mvpoly_poly_lem (fun a => submoduleDef_248 a ∈ V ∧ ∀ i, |a i| ≤ Y) (propIndicator sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← IsConvexMeasureExistsPred82] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) abelianHeightsDef_260)))
  obtain ⟨ν, n1, polynomial_rings_not_lem_24⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • submoduleDef_248 w + ∑ l, (ν l : ℚ) • submoduleDef_248 (g l)) P ≠ 0 := by
    by_contra! z
    have := sum_eq_zero_of_mvpoly_poly_lem_30 _ _ coeffDef_30 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : IsPolynomialRingsEqPred490 D.n ℤ, ∑ l, (ν l : ℚ) • submoduleDef_248 (g l) = submoduleDef_248 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [submoduleDef_248, Finset.sum_apply], fun i =>
      (IsMvpolyPolyCardExistsPred10 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (IsConvexMeasureExistsPred82 ▸ Nat.mul_le_mul_right _ mvpolyPolySumDef_62))⟩
  have witt_subspace_eq_lem_2272 : submoduleDef_248 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at polynomial_rings_not_lem_24
  have e : ∀ (k : ℤ) (u : IsPolynomialRingsEqPred490 D.n ℤ), submoduleDef_248 (k • u + s) = (k : ℚ) • submoduleDef_248 u + submoduleDef_248 s := fun k u => funext fun i => by simp [submoduleDef_248]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -matrixLinearDef_2 D (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t₀) + matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s) :=
      funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]
    have mvpoly_poly_eq_lem_1986 := hA (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s)) x
    have polynomial_rings_eq_lem_4406 : ‖matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast]; exact_mod_cast s2 i
    have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_right (mul_le_mul hK polynomial_rings_eq_lem_4406 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have polynomial_rings_exists_lem_690 := h0 x hx
    have core_arithmetic_le_lem_4402 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast convexMeasureDef_642 : (1 : ℝ) ≤ l) polynomial_rings_exists_lem_690 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at mvpoly_poly_eq_lem_1986
    rw [matrixLinearDef_2] at core_arithmetic_le_lem_4402
    rw [e', matrixLinearDef_2, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 s) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := abs_le_of_card_lem_8 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ abelianHeightsDef_260) witt_subspace_eq_lem_2272) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, complexAnalyticDef_38 x hx, smul_zero]
  · refine ⟨_, x, x1, core_arithmetic_le_lem_5742, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (complexAnalyticDef_128 i) (Int.natCast_nonneg _)

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
