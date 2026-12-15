import Proofs.AbelianHeights.FieldFinPlaceLog

namespace Arithmetic2.LevelSeven.Field
open MvPolynomial Arithmetic2.LevelSeven.ExplicitInequalities NumberField Height Module

theorem polynomial_rings_eq_lem_446 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y k) = matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (i x) (i y) k := by simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem abelian_heights_eq_zero_of_mvpoly_poly_lem_2 {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem matrix_linear_le_lem_2140 {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + polynomialRingsDef_480 n) ^ 6 + (J + polynomialRingsDef_480 n) ^ 3 + polynomialRingsDef_480 n + (3 * n + 2) + 20 ≤ (J + polynomialRingsDef_480 n) ^ 7 := by
  have a : 9 * n ≤ polynomialRingsDef_480 n := Nat.le_self_pow (by norm_num) _
  have b : J + polynomialRingsDef_480 n ≤ (J + polynomialRingsDef_480 n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + polynomialRingsDef_480 n) ^ 3 ≤ (J + polynomialRingsDef_480 n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + polynomialRingsDef_480 n) ^ 6 * 6 ≤ (J + polynomialRingsDef_480 n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem discr_log_abs_le_lem_46 : IsAbelianHeightsEqPred1060 := by
  intro e C G G' A hT hL IsConvexMeasureExistsPred82 hC hU h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 h_step_hyp_48100 h_step_hyp_13094 h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have polynomial_rings_lt_lem_158 : 0 ≤ IsPrimeSpectrumValExistsPred4 s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have convexMeasureDef_106 : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh convexMeasureDef_106 ⊢
  have MatrixLinearNs1506 : (5 : ℝ) ≤ polynomialRingsDef_12 n := by exact_mod_cast (by unfold polynomialRingsDef_12; omega : 5 ≤ polynomialRingsDef_12 n)
  have num : (2 * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 6 + (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 3 + polynomialRingsDef_480 n + (3 * n + 2) + 20 : ℝ) ≤ (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 7 := by
    exact_mod_cast matrix_linear_le_lem_2140 convexMeasureDef_106
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * polynomialRingsDef_988 G n + 1)).sup fun p =>
    A p.1 (coreArithmeticDef_438 n) p.2 (2 * polynomialRingsDef_12 n)) = S
  suffices h : logHeight s ≤ 2 * polynomialRingsDef_12 n * IsPrimeSpectrumValExistsPred4 s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * polynomialRingsDef_12 n * S *
      (1 + G' (finrank ℚ F * polynomialRingsDef_988 G n) * (1 + polynomialRingsDef_988 G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 6 + (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 3 + polynomialRingsDef_480 n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (polynomialRingsDef_12 n * S * (1 + G' (finrank ℚ F * polynomialRingsDef_988 G n) * (1 + polynomialRingsDef_988 G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have core_arithmetic_ne_zero_lem_70 : (0 : ℝ) ≤ finrank ℚ F * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 6 := by positivity
  have matrix_linear_le_lem_512 : (0 : ℝ) ≤ finrank ℚ F * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 3 := by positivity
  have core_arithmetic_iff_lem_736 : (0 : ℝ) ≤ finrank ℚ F * polynomialRingsDef_480 n := by positivity
  have matrix_linear_eq_lem_10522 : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have val_fld_5902 := mul_le_mul_of_nonneg_right MatrixLinearNs1506 polynomial_rings_lt_lem_158
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, matrix_linear_le_lem_2338, IsNormLePred22⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f matrix_linear_le_lem_2338 z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f matrix_linear_le_lem_2338 IsNormLePred22
  obtain ⟨E, _, _, artinGaloisDef_678, r', -, Φ', h_step_hyp_48670, cert⟩ := h_dvd_hyp_98 F n Ψ c s b x y fr G f IsConvexMeasureExistsPred82 matrix_linear_le_lem_2338 ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine core_arithmetic_eq_lem_23628 _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (abelian_heights_eq_zero_of_mvpoly_poly_lem_2 _ ?_) (funext (polynomial_rings_eq_lem_446 (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ artinGaloisDef_678.1)
  have combinatoricsGraphDef_404 : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, fr.inf, fr.sum, fr.combinatorics_graph_eq_lem_462,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, polynomial_rings_eq_lem_446], abelian_heights_eq_zero_of_mvpoly_poly_lem_2 i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, h_step_hyp_48670, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact combinatoricsGraphDef_404.point.2.2
  have IsMatrixLinearExistsPred624 : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have val_iff_lem_160 := h_step_hyp_13094 M n Ψ c _ _ _ _ combinatoricsGraphDef_404 (polynomialRingsDef_988 G n) f _ matrix_linear_le_lem_2338 hj (h_eq_hyp_32 n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) IsMatrixLinearExistsPred624
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f matrix_linear_le_lem_2338.1 (coreArithmeticDef_438 n) _ (2 * polynomialRingsDef_12 n) matrix_linear_le_lem_2338.2.2 M rfl (i x) (ae ▸ IsMatrixLinearExistsPred624)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at val_iff_lem_160 ln
  rcases val_iff_lem_160 with val_iff_lem_160 | val_iff_lem_160
  · have := mul_le_mul_of_nonneg_left val_iff_lem_160 d0.le
    linarith
  have MvpolyPolyCardStruct14 : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (coreArithmeticDef_438 n) (finrank ℚ M) (2 * polynomialRingsDef_12 n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * polynomialRingsDef_988 G n) * (1 + polynomialRingsDef_988 G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (coreArithmeticDef_438 n) p.2 (2 * polynomialRingsDef_12 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 matrix_linear_le_lem_2338.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * polynomialRingsDef_988 G n) := by positivity
    have a := mul_le_mul_of_nonneg_left artinGaloisDef_678.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * polynomialRingsDef_988 G n) * polynomialRingsDef_988 G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have MatrixLinearNs996 : (0 : ℝ) ≤ polynomialRingsDef_12 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) MatrixLinearNs996
  have a3 := mul_le_mul_of_nonneg_left (h_step_hyp_48100 F M i s p.2.1) MatrixLinearNs996
  have polynomial_rings_le_lem_1128 : (polynomialRingsDef_12 n : ℝ) * (1 / (((2 * polynomialRingsDef_12 n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at val_iff_lem_160
  have polynomial_rings_le_lem_1056 : ht x ≤ 2 * (polynomialRingsDef_12 n * (IsPrimeSpectrumValExistsPred4 s / finrank ℚ F)) + 2 * (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 6 + 2 * (polynomialRingsDef_12 n * (S *
      ((1 + G' (finrank ℚ F * polynomialRingsDef_988 G n) * (1 + polynomialRingsDef_988 G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have polynomial_rings_exists_lem_148 := mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1056 d0.le
  have a7 : finrank ℚ F * (polynomialRingsDef_12 n * (IsPrimeSpectrumValExistsPred4 s / finrank ℚ F)) = polynomialRingsDef_12 n * IsPrimeSpectrumValExistsPred4 s := by field_simp
  linarith

end Arithmetic2.LevelSeven.Field
