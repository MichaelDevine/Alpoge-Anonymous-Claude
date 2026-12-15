import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixSurj
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart3
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisEqPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix MvPolynomial

variable {g q m : ℕ} {C : Type} [AddCommGroup C] {X : CombinatoricsGraphNs30 g q C ⊥} {ψ : Fin m → V (Fin g) → ℂ}

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def matrixLinearDef_1514 (F G : V (Fin g) → ℂ) (x : V (Fin g)) : ℂ :=
  F ((2 : ℝ)⁻¹ • x) * G ((2 : ℝ)⁻¹ • x) ^ 3

private theorem matrix_linear_eq_lem_9728 (F G : V (Fin g) → ℂ) (w : V (Fin g)) :
    mvpoly_poly_eq_lem_4 1 ((2 : ℝ) • w) (matrixLinearDef_1514 F G) = matrixLinearDef_1514 (mvpoly_poly_eq_lem_4 1 w F) (mvpoly_poly_eq_lem_4 1 w G) := by
  funext x
  have e : ex ((1 : ℝ) * sym ((2 : ℝ) • w) x) = ex ((1 : ℝ) * sym w ((2 : ℝ)⁻¹ • x)) ^ 4 := by
    rw [ex, ex, ← Complex.exp_nat_mul, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    congr 1
    push_cast
    ring
  simp only [mvpoly_poly_eq_lem_4, matrixLinearDef_1514, e, smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  ring

private theorem matrix_linear_eq_lem_5046 (a b : ℂ) (F G : V (Fin g) → ℂ) :
    matrixLinearDef_1514 (a • F) (b • G) = (a * b ^ 3) • matrixLinearDef_1514 F G := by
  funext x
  simp only [matrixLinearDef_1514, Pi.smul_apply, smul_eq_mul]
  ring

private theorem matrix_linear_eq_lem_9060 {F : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω 1 F) :
    ComplexAnalyticNs154 Ω (1 / 4) fun x => F ((2 : ℝ)⁻¹ • x) := by
  obtain ⟨f, hf, val⟩ := hF
  refine ⟨fun z => f ((((2 : ℝ)⁻¹ : ℝ) : ℂ) • z), by fun_prop, fun x => ?_⟩
  simp only [val, Prod.smul_fst, matrix_linear_eq_lem_558, matrix_linear_eq_lem_5394, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem schemes_curves_prop_of_matrix_lem_10 {k k' : ℝ} {F G : V (Fin g) → ℂ} (hF : ComplexAnalyticNs154 Ω k F) (hG : ComplexAnalyticNs154 Ω k' G) :
    ComplexAnalyticNs154 Ω (k + k') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, artin_galois_eq_lem_10166]
  ring

private theorem matrix_linear_ne_zero_lem_598 (h : MatrixLinearNs1282 Ω) (p u : V (Fin g)) : ComplexAnalyticNs154 Ω 1 (matrixLinearDef_1514 (mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω)) (mvpoly_poly_eq_lem_4 1 u (CoreArithmeticNs1748 Ω))) ∧
    matrixLinearDef_1514 (mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω)) (mvpoly_poly_eq_lem_4 1 u (CoreArithmeticNs1748 Ω)) ≠ 0 := by
  have artin_galois_prop_lem_1672 (t) := matrix_linear_eq_lem_9060 (h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h t)
  have ne (t) : (fun x => mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω) ((2 : ℝ)⁻¹ • x)) ≠ 0 := fun z => h.complex_analytic_ne_zero_lem_26 (funext fun y => by
    have := congrFun z ((2 : ℝ) • (y - t))
    rw [inv_smul_smul₀ two_ne_zero, mvpoly_poly_eq_lem_4, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (torus_fourier_ne_zero_lem_4 _))
  have h₂ := schemes_curves_prop_of_matrix_lem_10 (artin_galois_prop_lem_1672 u) (artin_galois_prop_lem_1672 u)
  have h₃ := schemes_curves_prop_of_matrix_lem_10 h₂ (artin_galois_prop_lem_1672 u)
  have e : matrixLinearDef_1514 (mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω)) (mvpoly_poly_eq_lem_4 1 u (CoreArithmeticNs1748 Ω)) = _ * (_ * _ * _) := funext fun x =>
    congrArg (mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω) ((2 : ℝ)⁻¹ • x) * ·) (pow_three' (mvpoly_poly_eq_lem_4 1 u (CoreArithmeticNs1748 Ω) ((2 : ℝ)⁻¹ • x)))
  rw [e]
  exact ⟨by simpa only [show (1 / 4 : ℝ) + (1 / 4 + 1 / 4 + 1 / 4) = 1 by norm_num] using schemes_curves_prop_of_matrix_lem_10 (artin_galois_prop_lem_1672 p) h₃,
    (artin_galois_prop_lem_1672 p).core_arithmetic_ne_zero_lem_12 h h₃ (ne p) (h₂.core_arithmetic_ne_zero_lem_12 h (artin_galois_prop_lem_1672 u) ((artin_galois_prop_lem_1672 u).core_arithmetic_ne_zero_lem_12 h (artin_galois_prop_lem_1672 u) (ne u) (ne u)) (ne u))⟩

private theorem matrix_linear_eq_lem_6634 (h : MatrixLinearNs1282 Ω) (l) (p : V (Fin g)) : mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω)) =
    (ex (2 * sym p (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * ex (l.1 ⬝ᵥ l.2 : ℤ)) • mvpoly_poly_eq_lem_4 1 p (CoreArithmeticNs1748 Ω) := by
  have e := core_arithmetic_eq_of_matrix_lem_796 1 p (polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω)
  rw [h.complex_analytic_eq_lem_544, sum_mem_lem_46, ← artin_galois_ne_zero_lem_124] at e
  rw [mul_smul, e, core_arithmetic_eq_of_matrix_lem_796, add_comm p, smul_smul, ← artin_galois_eq_lem_10166, matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l)]
  congr 2
  push_cast
  ring

private theorem submodule_mem_lem_424 (h : MatrixLinearNs1282 Ω) (t : V (Fin g)) : mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω) ∈ Submodule.span ℂ (Set.range fun l =>
    matrixLinearDef_1514 (mvpoly_poly_eq_lem_4 1 ((2 : ℝ) • t + (4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω)) (mvpoly_poly_eq_lem_4 1 ((4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω))) := by
  obtain ⟨artin_galois_prop_lem_1672, ne⟩ := matrix_linear_ne_zero_lem_598 h ((3 / 2 : ℝ) • t) ((-1 / 2 : ℝ) • t)
  choose c hc using matrix_linear_eq_lem_6592 (m := 2) h even_two artin_galois_prop_lem_1672 fun l => by
    rw [Nat.cast_ofNat, matrix_linear_eq_lem_9728, matrix_linear_eq_lem_6634 h, matrix_linear_eq_lem_6634 h, matrix_linear_eq_lem_5046, pow_three', matrix_linear_eq_lem_5380,
      matrix_linear_eq_lem_5380]
    simp only [← artin_galois_eq_lem_10166]
    rw [complex_analytic_exists_lem_2 (t := 0) (2 * (l.1 ⬝ᵥ l.2)) (by push_cast; ring), torus_fourier_ne_zero_lem, one_smul]
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_zero_of_sum_lem (m := 2)).trans_ne (smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ne))
  have c₀ : c b ≠ 0 := fun z => hb (by rw [hc, z, zero_smul])
  have e := congrArg (mvpoly_poly_eq_lem_4 1 (t - IsConvexMeasureExistsPred2 b)) (hc b)
  rw [sum_mem_lem_46, core_arithmetic_eq_of_matrix_lem_796, sub_add_cancel, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c₀ (torus_fourier_ne_zero_lem_4 _)), P, sum_mem_lem_1646] at e
  rw [← e]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun d _ => ?_)
  have w : t - IsConvexMeasureExistsPred2 b + polynomial_rings_ne_zero_of_matrix_abs_lem (up d) = (2 : ℝ) • ((2 : ℝ)⁻¹ • t + (4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • up d + (-1 : ℤ) • up b)) := by
    rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, witt_eq_of_prime_lem_20]
    push_cast
    module
  rw [S, sum_mem_lem_46, sum_mem_lem_46, core_arithmetic_eq_of_matrix_lem_796, w, matrix_linear_eq_lem_9728, core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, matrix_linear_eq_lem_5046]
  iterate 4 refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ⟨(2 : ℤ) • up d + (-1 : ℤ) • up b, ?_⟩
  beta_reduce
  congr 2 <;> module

end

private theorem mvpoly_poly_eq_lem_1842 (Q : MvPolynomial (Fin m) ℂ) (x : V (Fin g)) : aeval ψ Q x = eval (fun i => ψ i x) Q := by
  induction Q using MvPolynomial.induction_on <;> simp [*]

private theorem CombinatoricsGraphNs30.SchemesCurvesNs554.schemes_curves_prop_of_submodule_lem_2 (s : X.SchemesCurvesNs554 ψ) (j : ℕ) {t : V (Fin g)}
    (ht : TorusFourierNs6 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • t)) : (fun x => mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 X.Ω) ((2 : ℝ) ^ j • x)) ∈
      (homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap := by
  induction j generalizing t with
  | zero =>
    simp only [pow_zero, one_smul] at ht ⊢
    obtain ⟨c, hc⟩ := s.core_arithmetic_exists_lem_702 ht
    have : (fun x => mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 X.Ω) x) = ∑ i, c i • ψ i := funext fun x => by
      rw [hc, Finset.sum_apply]
      rfl
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨MvPolynomial.X i, isHomogeneous_X _ _, aeval_X _ _⟩
  | succ j ih =>
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ (j + 1) • x)
      ((homogeneousSubmodule (Fin m) ℂ (4 ^ (j + 1))).map (aeval ψ).toLinearMap))).2 ?_ (submodule_mem_lem_424 X.absDef_314 t)
    rintro _ ⟨l, rfl⟩
    have dual : TorusFourierNs6 X.map.ker ((16 : ℝ) • (2 : ℝ) ^ j • (4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) := fun y hy => by
      obtain ⟨l', rfl⟩ := X.integral y hy
      rw [matrix_linear_eq_lem_5380, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_4696]
      generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z
      exact ⟨4 * 2 ^ j * z, by push_cast; ring⟩
    obtain ⟨Q, hQ, e⟩ := ih (t := (2 : ℝ) • t + (4 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) (by
      rw [smul_add, smul_add, smul_smul _ 2, ← pow_succ]
      exact ht.add dual)
    obtain ⟨R, hR, e'⟩ := ih dual
    refine ⟨Q * R ^ 3, ?_, funext fun x => ?_⟩
    · rw [show 4 ^ (j + 1) = 4 ^ j + 4 ^ j * 3 by ring]
      exact IsHomogeneous.mul hQ (IsHomogeneous.pow hR 3)
    · rw [AlgHom.toLinearMap_apply] at e e' ⊢
      rw [map_mul, map_pow, e, e', LinearMap.funLeft_apply]
      simp only [matrixLinearDef_1514, smul_smul, pow_succ' (2 : ℝ), inv_mul_cancel_left₀ (two_ne_zero' ℝ)]
      rfl

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.mvpoly_poly_eq_lem_1528 (s : X.SchemesCurvesNs554 ψ) (j : ℕ) {F : V (Fin g) → ℂ} (artin_galois_prop_lem_1672 : ComplexAnalyticNs154 X.Ω 1 F)
    (period : ∀ l, X.map l = 0 → mvpoly_poly_eq_lem_4 1 ((16 * 2 ^ j) • l) F = F) : ∃ Q : MvPolynomial (Fin m) ℂ,
      Q.IsHomogeneous (4 ^ j) ∧ ∀ x, F (2 ^ j • x) = eval (fun i => ψ i x) Q := by
  have cast (x : V (Fin g)) : 2 ^ j • x = (2 : ℝ) ^ j • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, Nat.cast_ofNat]
  have r₀ : (2 : ℝ) ^ j ≠ 0 := by positivity
  obtain ⟨Y, h_step_hyp_61992, -, hY⟩ := X.artin_galois_eq_lem_7086 (n := 2 ^ j) (by positivity)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hY
  have mem := submodule_sum_ne_zero_lem _ _ _ _ Y F ⟨h_step_hyp_61992 ▸ artin_galois_prop_lem_1672, fun l hl => by
    have := period _ ((hY l).symm.trans hl)
    rwa [mul_smul, cast, smul_inv_smul₀ r₀] at this⟩
  obtain ⟨Q, hQ, e⟩ := (Submodule.span_le (p := Submodule.comap (LinearMap.funLeft ℂ ℂ fun x => (2 : ℝ) ^ j • x)
    ((homogeneousSubmodule (Fin m) ℂ (4 ^ j)).map (aeval ψ).toLinearMap))).2 (by
      rintro _ ⟨b, rfl⟩
      unfold CombinatoricsGraphNs30.matrix_linear_prop_lem_16
      split_ifs with d
      · rw [h_step_hyp_61992]
        refine s.schemes_curves_prop_of_submodule_lem_2 j fun y hy => ?_
        obtain ⟨n, hn⟩ := d ((2 : ℝ) ^ j • y) ((hY _).trans (by rwa [inv_smul_smul₀ r₀]))
        exact ⟨n, by rw [← hn, smul_comm, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]⟩
      · exact Submodule.zero_mem _) mem
  exact ⟨Q, hQ, fun x => by rw [cast, ← mvpoly_poly_eq_lem_1842]; exact (congrFun e x).symm⟩

theorem CombinatoricsGraphNs30.SchemesCurvesNs554.polynomial_rings_exists_lem_406 (s : X.SchemesCurvesNs554 ψ) : ∃ D : Fin m → MvPolynomial (Fin m) ℂ,
    ∀ i, (D i).IsHomogeneous 4 ∧ ∀ x, ψ i (2 • x) = eval (fun i => ψ i x) (D i) := by
  choose D hD using fun i => s.mvpoly_poly_eq_lem_1528 1 (s.isTheta i).1 fun l hl => by
    rw [mul_smul]
    exact (s.isTheta i).2 _ (by rw [map_nsmul, hl, smul_zero])
  exact ⟨D, hD⟩

end CoreArithmeticNs2522
