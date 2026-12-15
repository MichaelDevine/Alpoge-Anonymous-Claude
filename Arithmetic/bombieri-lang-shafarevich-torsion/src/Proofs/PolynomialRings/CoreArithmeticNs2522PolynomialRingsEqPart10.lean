import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1514

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : PolynomialRingsNs254 g q m C Γ} {Y' : PolynomialRingsNs254 g q m' C' Γ}

private theorem polynomial_rings_eq_of_matrix_lem_56 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (β : MatrixLinearNs1568 (Fin g) 2) (l) :
    mvpoly_poly_eq_lem_4 1 (16 • polynomial_rings_ne_zero_of_matrix_abs_lem l) (mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω)) = mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) := by
  funext x
  obtain ⟨w, hw⟩ := matrix_linear_exists_lem_1284 β
  have e : 16 • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem ((16 : ℤ) • l) := by
    rw [matrix_linear_eq_zero_lem_1018, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [mvpoly_poly_eq_lem_4, e, complex_analytic_eq_lem_326 h_step_hyp_61992, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← mul_assoc, ← artin_galois_eq_lem_10166, ← matrix_linear_eq_lem_5380,
    show (2 : ℝ) • IsConvexMeasureExistsPred2 β = polynomial_rings_ne_zero_of_matrix_abs_lem w from hw, matrix_linear_eq_lem_4696]
  refine (congrArg (· * _) ((complex_analytic_exists_lem_2 (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans torus_fourier_ne_zero_lem)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem PolynomialRingsNs254.PolynomialRingsNs2152.polynomial_rings_exists_of_matrix_lem_2 {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.PolynomialRingsNs2152 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (linear : ∀ a, convex_measure_exists_lem_240 Ω (W a) = T *ᵥ convex_measure_exists_lem_240 Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = polynomial_rings_ne_zero_of_matrix_abs_lem l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.IsArtinGaloisExistsPred326 Y' (4 ^ j) (Y.matrix_linear_prop_lem_2 Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h_step_hyp_61992 even_two two_ne_zero 0)
  rw [witt_subspace_ne_zero_lem_248 h_step_hyp_61992] at hβ
  replace hβ : mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have sum_eq_lem_1672 (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.matrix_linear_eq_of_submodule_lem_32.mvpoly_poly_eq_lem_1528 j (F := fun x => Y'.ψ i (r • U x) * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) (r • W x)) ?_ fun l hl => ?_
    · have artin_galois_prop_lem_1672 := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem (k := 1) Y.cover.absDef_314 (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.absDef_314, h_step_hyp_61992⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.matrix_linear_eq_of_submodule_lem_32.isTheta i).1, h_step_hyp_61992.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h_step_hyp_61992 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [matrix_linear_eq_lem_5394, linear', smul_mulVec],
          fun a => by simp [matrix_linear_eq_lem_5394, linear, smul_mulVec]⟩)
        fun a b => by simpa using sum_eq_lem_1672 a b
      simpa using artin_galois_prop_lem_1672
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.matrix_linear_eq_of_submodule_lem_32.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (polynomial_rings_eq_of_matrix_lem_56 h_step_hyp_61992 β l') (r • W x)
      rw [← p, ← p', mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4.eq_1 1 (16 • U l), mvpoly_poly_eq_lem_4.eq_1 1 (16 • polynomial_rings_ne_zero_of_matrix_abs_lem l'), ← sum_eq_lem_1672, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, artin_galois_eq_lem_10166]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.mvpolyPolyDef_1202 a) (Q i) = mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) (W (16 • a)) * Y'.mvpolyPolyDef_1202 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.polynomial_rings_ne_zero_lem_448 (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := polynomial_rings_eq_lem_648.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := polynomial_rings_eq_lem_648.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.mvpolyPolyDef_1202 a = fun i => c * Y.mvpolyPolyDef_1202 b i from funext hc, mvpoly_poly_eq_lem_336 (hQ i),
      value', hc']
    ring

end CoreArithmeticNs2522
