import Proofs.ComplexAnalytic.RComplexAnalyticExists
import Proofs.PolynomialRings.MatrixLinearNs2372PolynomialRings1074
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.R
open Matrix Complex Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct MatrixLinearNs4 IsAbsEqPred26 complexAnalyticDef_36 IsAbsExistsPred380)
open MatrixLinearNs2372.CurveReduction (IC polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 ArtinGaloisNs80 CoreArithmeticNs1650 MatrixLinearNs1270)
variable {g M m n : ℕ}

theorem artin_galois_le_lem_928 (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have mvpoly_poly_eq_lem_1986 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have polynomial_rings_eq_lem_4406 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have polynomial_rings_eq_lem_3516 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have polynomial_rings_exists_lem_690 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) mvpoly_poly_eq_lem_1986 m)
  have core_arithmetic_le_lem_4402 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW mvpoly_poly_eq_lem_1986 (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) polynomial_rings_eq_lem_3516 (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW h3 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406))
  have val_fld_2500 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.convex_measure_eq_lem_7308 (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402) polynomial_rings_eq_lem_3516) c) (Nat.le_add_right _ _),
    CoreArithmeticNs4000.submodule_abs_le_lem_32 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) (hk.trans (CoreArithmeticNs4000.matrix_linear_exists_lem_1464 hW k))
      (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW (CoreArithmeticNs4000.core_arithmetic_eq_lem_826 hW (by positivity) (CoreArithmeticNs4000.core_arithmetic_eq_lem_15122 hW polynomial_rings_exists_lem_690 val_fld_2500) core_arithmetic_le_lem_4402) val_fld_2500)) (Nat.le_add_left _ _)⟩
theorem convex_measure_le_lem_1108 {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : mvpolyPolyDef_588 T →+* F} (CoreArithmeticNs2062 : ArtinGaloisNs80 S X Z T ξ ev N) (i : Fin m) : CurveReduction.deg_ne_lem T (N * ξ i) ≤ X := by
  have := CoreArithmeticNs2062.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := CoreArithmeticNs98 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (CoreArithmeticNs98 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := CoreArithmeticNs98 T) a).trans CoreArithmeticNs2062.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 {σ L : Type} [Field L] {T : σ → L} (φ : mvpolyPolyDef_588 T →+* ℂ) {a : L} (h : a ∈ mvpolyPolyDef_588 T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (mvpolyPolyDef_146 T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, mvpolyPolyDef_146 T f ∈ mvpolyPolyDef_588 T := CurveReduction.artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) (CurveReduction.artin_galois_mem_lem_198 T)
  rw [Polynomial.eval₂_eq_sum_range, CurveReduction.sum_mem_lem_4 φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), CurveReduction.artin_galois_eq_zero_lem_6] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CurveReduction.artin_galois_mem_lem_24 φ (h2 _) (pow_mem h k), CurveReduction.artin_galois_iff_of_mvpoly_poly_lem_54, CurveReduction.artin_galois_eq_zero_lem_8 φ h, CurveReduction.mvpoly_poly_mem_lem_304 φ (CurveReduction.artin_galois_mem_lem_198 T)]; rfl

theorem artin_galois_eq_lem_3910 (sqrtNormIntegralDef : ArtinGaloisNs94) (p1 : CurveReduction.PolynomialRingsNs244) (h3 : CurveReduction.MatrixLinearNs1458) (artin_galois_eq_lem_10278 : MatrixLinearNs1854.ArtinGaloisNs678) (artin_galois_eq_lem_1364 : MatrixLinearNs1854.CoreArithmeticNs2394) : IsPolynomialRingsExistsPred442 := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, ComplexAnalyticNs18⟩, -⟩, -, ce, norm_le_lem_740⟩
  obtain ⟨C, hC⟩ := artin_galois_eq_lem_1364 g M c' 𝒯 ComplexAnalyticNs18 c1
  obtain ⟨e, he⟩ := artin_galois_le_lem_928 m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ CoreArithmeticNs2062 hX hY ConvexMeasureNs1758 W hW p hp ⟨q, a, q0, witt_subspace_eq_lem_336, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := ConvexMeasureNs1758.matrix_linear_nonempty_lem_12 p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, mvpoly_poly_le_lem_312]
  have core_arithmetic_eq_lem_15176 : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [CurveReduction.artin_galois_mem_lem_24 φ (natCast_mem _ N) (witt_subspace_mem_lem_138 CoreArithmeticNs2062.pos (CoreArithmeticNs2062.hs i).1), CurveReduction.sum_mem_lem, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h3 _ L T CoreArithmeticNs2062.basis _ (CoreArithmeticNs2062.hs i).1
      have polynomial_rings_le_lem_1056 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_216 φ (CoreArithmeticNs2062.hs i).artin_galois_le_lem_2152 (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, core_arithmetic_eq_lem_15176] at polynomial_rings_le_lem_1056
      have := CoreArithmeticNs4000.nat_deg_le_of_mvpoly_poly_lem_30 a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (polynomial_rings_le_lem_1128 _ _ (one_le_pow₀ one_le_two) (CoreArithmeticNs2062.hs i) k)).1) _ polynomial_rings_le_lem_1056
      exact ⟨this.1, this.2.trans (a2 ▸ convex_measure_le_lem_1108 CoreArithmeticNs2062 i)⟩
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := CoreArithmeticNs4000.discr_finrank_log_eventually_lem _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast CoreArithmeticNs2062.pos.ne')
  have linear_recurrence_eq_lem_844 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (linear_recurrence_eq_lem_320 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have core_arithmetic_prop_lem_2620 : MatrixLinearNs1854.ArtinGaloisNs846 M k (lin_indep_iff_of_mvpoly_poly_lem p.2) := ⟨hτ, linear_recurrence_eq_lem_486, hz ▸ linear_recurrence_eq_lem_844 _, fun c₁ c => by
    have := div_mem (linear_recurrence_eq_lem_844 (I.u c)) (linear_recurrence_eq_lem_844 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, artin_galois_eq_lem_56, artin_galois_eq_lem_56, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MatrixLinearNs1854.PolynomialRingsNs56 M k (lin_indep_iff_of_mvpoly_poly_lem p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (lin_indep_iff_of_mvpoly_poly_lem p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← artin_galois_eq_lem_56, ← (hr c).1, mul_assoc]
    refine ⟨linear_recurrence_eq_lem_320 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have schemesCurvesDef_666 : ∀ x ∈ mvpolyPolyDef_588 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [CurveReduction.artin_galois_eq_lem_2930 _ hx, CurveReduction.artin_galois_eq_lem_2930 _ hx]; rfl
    have mvpoly_poly_eq_lem_1986 := (CoreArithmeticNs2062.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [schemesCurvesDef_666 _ (CurveReduction.artin_galois_mem_lem_198 T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [schemesCurvesDef_666 _ (CoreArithmeticNs2062.hs _).artin_galois_le_lem_2152, core_arithmetic_eq_lem_15176] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (mvpoly_poly_eq_lem_1986.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := he X Y _ W hX hY hW (by simpa using linear_recurrence_eq_lem_500)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := norm_le_lem_740 _ k _ core_arithmetic_prop_lem_2620 ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := (artin_galois_eq_lem_10278 g γ _).2 M c' 𝒯 k ComplexAnalyticNs18 hM core_arithmetic_prop_lem_2620
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [IsAbsExistsPred380, show sym (complexAnalyticDef_36 γ (complexAnalyticDef_116 false p.2.1)) = _ from matrix_eq_lem_2478 (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).1.1]
  exact ((hC _ k _ (PolynomialRingsNs1926.polynomial_rings_prop_lem_1074 hγ c2 c1.le) core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850 _ ho) i j).trans polynomial_rings_not_lem_24).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end MatrixLinearNs2372.ComplexAnalyticNs108.R
