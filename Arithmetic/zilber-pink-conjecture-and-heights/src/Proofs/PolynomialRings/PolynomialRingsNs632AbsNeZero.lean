import Proofs.CombinatoricsGraph.HSuppCoeffNorm
import Proofs.PolynomialRings.PolynomialRingsNs632ArtinGalois26

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H.PolynomialRingsNs632
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)
variable {D : PolynomialRingsNs280} {M w r Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ}
  {cd : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D) → ℂ} {A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ} {lam d₁ d₂ : ℂ} {i : Fin r}
theorem abs_ne_zero_lem_34 (a : ∀ j i, A j i ∈ AlgebraicNumbers) (h₁ : d₁ ∈ AlgebraicNumbers) (h₂ : d₂ ∈ AlgebraicNumbers)
    (h : MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w) (z x)) y) (h0 : coreArithmeticDef_2880 z A y 0 ≠ 0) :
    MatrixLinearNs838 {x ∈ D.X | coreArithmeticDef_2880 z A x 0 ≠ 0} (coreArithmeticDef_1360 w z β A lam d₁ d₂ i) y := by
  let l : Fin (deriv_eq_zero_lem D + 1) → MvPolynomial (Option (Fin r)) AlgebraicNumbers := fun j => ∑ k, C ⟨A j k, a j k⟩ * X (some k)
  have e : ∀ (G : ℂ) x j, aeval (fun o : Option _ => o.elim G (z x)) (l j) = coreArithmeticDef_2880 z A x j := fun G x j => by
    simp only [l, map_sum, map_mul, aeval_C, aeval_X]; rfl
  refine h.core_arithmetic_eq_lem_300 (l 0) (fun o => o.elim (C ⟨d₂, h₂⟩ * X none) (·.elim (C ⟨d₁, h₁⟩ * X (some i)) (l ·.succ)))
    (·.elim (w * (deriv_eq_zero_lem D + 1) + 1) fun _ => 1) (by rwa [e]) ⟨h.1, h0⟩ fun x m => ⟨m.1, by rw [e]; exact m.2, ?_⟩
  rintro (_ | _ | j) <;> simp only [Option.elim_none, Option.elim_some, e, map_mul, aeval_C, aeval_X, pow_one] <;> rfl

theorem artin_galois_exists_lem_488 {τ : Type} [Fintype τ] {x : τ → ℂ} {a : ℂ} {B : ℝ} {Q : ℕ} (h : CombinatoricsGraphNs884 B Q a x) :
    ∃ R : Polynomial (MvPolynomial τ AlgebraicNumbers), R ≠ 0 ∧ R.eval₂ (eval₂Hom AlgebraicNumbers.subtype x) a = 0 := by
  obtain ⟨P, a, b, -⟩ := h
  let ι : MvpolyPolyStruct30 →+* AlgebraicNumbers := MvpolyPolyStruct30.subtype.codRestrict AlgebraicNumbers mvpoly_poly_coeff_ne_zero_lem_18
  refine ⟨_, (a.map (map ι)).ne_zero, ?_⟩
  rw [Polynomial.eval₂_map, ← b]
  exact congrArg (P.eval₂ · _) (ringHom_ext (fun r => by simp [ι]) fun k => by simp)

theorem sum_eq_of_diff_lem (bs : IsConvexMeasureEqPred2) (deriv_norm_integral_le_lem_2 : MvpolyPolyIdealStruct6) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (matrix_linear_eq_lem_6810 : IsNormSumProdLtPred) (c : MatrixLinearNs1998 D β cd) (E : CoreArithmeticNs40 D M w z Δ) (artin_galois_mem_lem_526 : IsNcardAbsEqZeroPred z A)
    {𝒰 : Set (Fin (deriv_eq_zero_lem D + 1) → ℂ)} (polynomial_rings_iff_lem_290 : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • coreArithmeticDef_2880 z A p.1) 𝒰)
    (polynomial_rings_lt_lem_158 : ∀ y ∈ D.X, ∀ l : ℂ, l • coreArithmeticDef_2880 z A y ∈ 𝒰 → deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ≠ 0) {q : Fin (deriv_eq_zero_lem D) → MvPolynomial (Fin (deriv_eq_zero_lem D)) MvpolyPolyStruct30} {C : ℝ}
    (absDef_436 : ∀ x, (∀ j, complexAnalyticDef_58 x (q j) ≠ 0) → ∃ f, ∃ ψ : (Fin (deriv_eq_zero_lem D) → ℂ) → Fin (deriv_eq_zero_lem D) → ℂ, IsPolynomialRingsEqZeroPred q x f ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, Fin.cons 1 (ψ v) ∈ 𝒰) ∧
        ‖∏ j, f j‖ ≤ C * ‖(fderiv ℂ ψ 0).det‖)
    (h : MatrixLinearNs838 {x ∈ D.X | coreArithmeticDef_2880 z A x 0 ≠ 0} (coreArithmeticDef_1360 w z β A lam d₁ d₂ i) y) (matrixLinearDef_936 : coreArithmeticDef_1360 w z β A lam d₁ d₂ i y none ≠ 0) {B : ℝ} {Q : ℕ}
    (al : ∀ o, CombinatoricsGraphNs884 B Q (coreArithmeticDef_1360 w z β A lam d₁ d₂ i y o) (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y))) :
    ∃ m m' : ℕ, ∀ N₀, ∃ N ≥ N₀, ∃ K ≥ 0, ∀ v ∈ PolynomialRingsNs2010 (coreArithmeticDef_1360 w z β A lam d₁ d₂ i y), v none ≠ 0 →
      (∀ k, complexAnalyticDef_58 (v ∘ some ∘ some) (q k) ≠ 0) → ∃ f, IsPolynomialRingsEqZeroPred q (v ∘ some ∘ some) f ∧
        ‖v (some none) / v none * (∏ k, f k) ^ w‖ ^ N * ‖∏ k, f k‖ ^ m ≤ K * ‖v none‖ ^ m' := by
  refine ⟨w * (deriv_eq_zero_lem D + 1) + 1, deriv_eq_zero_lem D + 1, fun N => ⟨N * (deriv_eq_zero_lem D + 1), Nat.le_mul_of_pos_right N (Nat.succ_pos _), ?_⟩⟩
  obtain ⟨K, K0, k⟩ := matrix_linear_eq_lem_6810 D M w β (coreArithmeticDef_2880 z A) (z · i) 𝒰 N E.pos.2.1 E.pos.2.2.1 c.bs (witt_subspace_eq_lem_2006 E A) (E.polynomial_rings_iff_lem_218 i) polynomial_rings_iff_lem_290 polynomial_rings_lt_lem_158
  refine ⟨(‖d₁‖ / ‖d₂ * lam‖) ^ (N * (deriv_eq_zero_lem D + 1)) * |C| ^ (w * (N + 1) * (deriv_eq_zero_lem D + 1) + 1) * K / ‖d₂ * lam‖ ^ (deriv_eq_zero_lem D + 1),
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      (pow_nonneg (abs_nonneg _) _)) K0) (pow_nonneg (norm_nonneg _) _), fun v m v0 q0 => ?_⟩
  have id := c.propIndicator (fun j => (witt_subspace_eq_lem_2006 E A j).1.1) h.1.1 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1
    (right_ne_zero_of_mul (right_ne_zero_of_mul (div_ne_zero_iff.1 matrixLinearDef_936).1)))
  obtain ⟨x, a, s0, rfl⟩ := polynomial_rings_exists_lem_812 (lam := lam) (d₁ := d₁) (d₂ := d₂) (i := i) bs deriv_norm_integral_le_lem_2 pr c E artin_galois_mem_lem_526 (fun P k => matrix_det_eq_lem_252.1 (h.IsSumLtPred (some ∘ some)
    (fun F k => polynomial_rings_frequently_of_mvpoly_poly_lem id F fun x a b => k x ⟨a, b⟩) (fun o => artin_galois_exists_lem_488 (al o)) P fun x a => k x a.1 a.2) v m) v0
  obtain ⟨f, ψ, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864⟩ := absDef_436 _ q0
  have b := k x a ψ s0 r2 matrix_linear_le_lem_238 matrix_linear_le_lem_1950
  replace v0 : d₂ * lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) x ^ w ≠ 0 := (mul_assoc d₂ lam _).trans_ne (div_ne_zero_iff.1 v0).1
  rw [norm_mul, norm_pow] at b
  refine ⟨f, r1, ?_⟩
  have := abelian_heights_le_lem_14 (norm_nonneg _) (norm_pos_iff.2 s0) (norm_pos_iff.2 ((pow_ne_zero_iff E.pos.2.2.2.1.ne').1 (right_ne_zero_of_mul v0)))
    (norm_nonneg _) (norm_nonneg d₁) (norm_pos_iff.2 (left_ne_zero_of_mul v0)) (abs_nonneg C)
    (val_fld_864.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) b
  simpa only [coreArithmeticDef_1360, artinGaloisDef_26, Option.elim_none, Option.elim_some, norm_mul, norm_div, norm_pow, mul_assoc] using this

end PureShimura.PolynomialRingsNs1568.H.PolynomialRingsNs632
