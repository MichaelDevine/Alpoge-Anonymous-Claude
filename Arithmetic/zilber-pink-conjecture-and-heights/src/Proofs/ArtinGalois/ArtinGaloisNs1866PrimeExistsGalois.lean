import Proofs.ArtinGalois.MatrixLinearNs1606MatrixEq1264

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2080.ArtinGaloisNs1866
open Matrix Complex Polynomial PureShimura.L PureShimura.H PureShimura.H.MatrixLinearNs1606
open PureShimura.N.MatrixLinearNs1030 (ArtinGaloisNs818 artin_galois_eq_lem_7482)
open PureShimuraBounds (A ContainsSpecialLinear)
open PureShimuraBounds.ArtinGaloisNs2270 (up matrix_linear_mem_of_mvpoly_poly_lem_134 IsAbelianHeightsLePred24 core_arithmetic_le_lem_5182)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}

set_option maxHeartbeats 800000 in
theorem prime_exists_of_galois_finrank_lem (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) (mvpoly_poly_ideal_eq_zero_lem_18 : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyTotDegExistsPred32) {R N₀ : ℕ} (sd : PureShimuraBounds.ArtinGaloisNs818 D R) (ideal_norm_ideal_iff_lem : PureShimuraBounds.PolynomialRingsNs1402.CoreArithmeticNs782 D R y) (MatrixLinearNs996 : 0 < N₀)
    (h_ne_zero_hyp_38 : N₀ ≤ R) {K : AlgClosureLoc10} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (matrix_eq_lem_622 : I ∈ K)
    (IsNormNormLePred : ∀ i, mvpoly_poly_eq_lem_10 y i ∈ K) (θ : K) (t0 : PureShimuraBounds.PolynomialRingsNs410 (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, complexAnalyticDef_62 D q g ∧ matrix_linear_eq_lem_120 D g y = y ∧
        (∀ i j, ArtinGaloisNs818 K q (coeff_deg_sum_mem_lem g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, MatrixLinearNs746 D y (σ ∘ v)) → ∃ l, ArtinGaloisNs818 K q l ∧ coeff_deg_sum_mem_lem g *ᵥ v = l • v) ∧
        Commute (coeff_deg_sum_mem_lem g) (D.artinGaloisDef_152 y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (coeff_deg_sum_mem_lem g)) ∧ ∃ π, ∃ H ∈ matrixDef _ O.toSubring, ∃ H' ∈ matrixDef _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ coeff_deg_sum_mem_lem g = H * (core_arithmetic_le_lem_90 D y π).map σ ∧ coeff_deg_sum_mem_lem g⁻¹ = (core_arithmetic_le_lem_90 D y π⁻¹).map σ * H' ∧
          (D.mvpoly_poly_coeff_ne_zero_lem y).map σ ∈ matrixDef _ O.toSubring ∧ (D.pm y).map σ ∈ matrixDef _ O.toSubring := by
  have c := ideal_norm_ideal_iff_lem.1
  have abs_lt_lem_418 := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := finrank_exists_of_galois_lem_2 artinGaloisDef_260 c K matrix_eq_lem_622 IsNormNormLePred
  replace sl := sl.trans rk
  have matrixLinearDef_666 := galois_eq_lem_2 K
  have mvpolyPolyMvpolyDef_106 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have abelianHeightsDef_526 : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [mvpolyPolyMvpolyDef_106, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, mvpoly_poly_tot_deg_exists_lem_18⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → PureShimuraBounds.PolynomialRingsNs410 (A 1 R) z := by
    obtain ⟨P, P0, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := t0
    have val_iff_lem_160 := minpoly.isIntegrallyClosed_dvd t1 MatrixLinearNs1854
    exact ⟨(natDegree_le_of_dvd val_iff_lem_160 P0).trans PolynomialRingsNs244, fun z e => ⟨P, P0, PolynomialRingsNs244, BinaryPolynomial, aeval_eq_zero_of_dvd_aeval_eq_zero val_iff_lem_160 e⟩⟩
  have mvpolyPolyDef_182 := minpoly.monic t1
  have core_arithmetic_eq_lem_16174 := minpoly.natDegree_pos t1
  clear mvpolyPolyMvpolyDef_106
  generalize minpoly ℤ θ = f at abelianHeightsDef_526 r1 fd mvpoly_poly_tot_deg_exists_lem_18 mvpolyPolyDef_182 core_arithmetic_eq_lem_16174
  obtain ⟨c₁, c1, h1⟩ := mvpoly_poly_ideal_eq_zero_lem_18 (A 4 R) f (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (up fd) (witt_subspace_eq_lem_6 abs_lt_lem_418 mvpolyPolyDef_182 fd mvpoly_poly_tot_deg_exists_lem_18) mvpolyPolyDef_182 core_arithmetic_eq_lem_16174
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860
  obtain ⟨T, PolynomialRingsNs736, artinGaloisDef_540, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, IsCoreArithmeticEqPred2272⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, witt_subspace_eq_lem_6 abs_lt_lem_418 mvpolyPolyDef_182 fd mvpoly_poly_tot_deg_exists_lem_18, fun z e => by
      have u := (PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 _ z (mvpoly_poly_tot_deg_exists_lem_18 z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, WittSubspaceWeightNs10, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, PureShimuraBounds.PolynomialRingsNs410 (A 2 R) z → ArtinGaloisNs818 K N₁ z :=
    ⟨_, PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 le_rfl (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (linear_recurrence_eq_lem_486 i j).1 (PureShimuraBounds.ArtinGaloisNs2080.artin_galois_eq_lem_1722 sd ideal_norm_ideal_iff_lem.2 i j).1) (sk _ (linear_recurrence_eq_lem_486 i j).2 (PureShimuraBounds.ArtinGaloisNs2080.artin_galois_eq_lem_1722 sd ideal_norm_ideal_iff_lem.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (PureShimuraBounds.ArtinGaloisNs2080.artin_galois_eq_lem_592 abs_lt_lem_418 (mvpoly_poly_tot_deg_exists_lem_18 _ (abelianHeightsDef_526 τ).2) (mvpoly_poly_tot_deg_exists_lem_18 _ (abelianHeightsDef_526 τ').2)))).2.1
  obtain ⟨e₀, PolynomialRingsNs1206, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun Z N z n0 n1 => ?_⟩
  have mvpoly_poly_eq_lem_1986 : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 mvpoly_poly_eq_lem_1986.le)
  rw [Int.natCast_dvd_natCast] at core_arithmetic_le_lem_1308
  obtain ⟨a, sum_mem_lem_1264, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := sum_mem_lem_1990 artinGaloisDef_540 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (core_arithmetic_eq_lem_60 z (pow_one Z).ge (core_arithmetic_ne_zero_lem_632 z (N₀ * N₁))) c₁)) a2
  rw [he₂] at polynomial_rings_le_lem_1128
  replace a3 := a3.trans polynomial_rings_le_lem_1056
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := IsCoreArithmeticEqPred2272 w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 sum_mem_lem_1264
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 polynomial_rings_le_lem_1056
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := norm_lt_of_prime_lem l1
  have v1 := polynomial_rings_le_lem_1078 N₁ fun d => core_arithmetic_le_lem_1308 ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (core_arithmetic_le_lem_1400 _ (h.map σ.toRingHom.toIntAlgHom)))
  have mvpolyPolyIdealDef_138 : ∀ σ : ℂ ≃+* ℂ, D.mvpoly_poly_coeff_ne_zero_lem y ∈ matrixDef _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ matrixDef _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨artin_galois_iff_lem_762.2 fun i j => io σ _ (h2 i j).1.2.1, artin_galois_iff_lem_762.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt matrix_linear_le_lem_2040)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have matrixLinearDef_510 : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos MatrixLinearNs996 WittSubspaceWeightNs10; omega, fun d => core_arithmetic_le_lem_1308 (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans matrixLinearDef_510) (linear_recurrence_eq_lem_500 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (matrix_det_eq_lem (matrix_det_eq_lem (matrix_det_eq_lem (matrix_det_eq_lem (matrix_det_eq_lem (hm.ge.trans (matrix_det_eq_lem (deriv_eq_lem_656 artinGaloisDef_540 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z polynomial_rings_le_lem_1128) (matrix_det_eq_lem (core_arithmetic_ne_zero_lem_632 z 2) polynomial_rings_le_lem_1128))) (core_arithmetic_ne_zero_lem_632 z 2)) (core_arithmetic_ne_zero_lem_632 z _)) (core_arithmetic_ne_zero_lem_632 z 2))
      (core_arithmetic_ne_zero_lem_632 z 2)) (core_arithmetic_ne_zero_lem_632 z _)) _).trans_eq (pow_mul ..).symm, matrix_linear_le_lem_2040,
    polynomial_rings_le_lem_1078 _ fun d => core_arithmetic_le_lem_1308 ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := matrixLinearDef_666 σ
  obtain ⟨i₀, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := linear_recurrence_eq_lem_500 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (abelianHeightsDef_526 _).1
  obtain ⟨ρ, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (abelianHeightsDef_526 (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (abelianHeightsDef_526 (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (abelianHeightsDef_526 _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have h_eq_hyp_8246 : π ≠ 0 := left_ne_zero_of_mul (matrix_linear_le_lem_512 ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have val_lt_lem_128 : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have h_le_hyp_9456 : ArtinGaloisNs818 K m₀ π ∧ ArtinGaloisNs818 K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (matrixLinearDef_666 σ').elim fun τ' h => by
      rw [val_lt_lem_128 σ' τ' h]
      exact hs _ (abelianHeightsDef_526 _).2
    refine ⟨ArtinGaloisNs818.up ⟨p1, (artin_galois_eq_lem_7482 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      ArtinGaloisNs818.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [matrix_linear_le_lem_512, mul_right_comm, mul_inv_cancel₀ h_eq_hyp_8246, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((core_arithmetic_le_lem_90 D y a).map σ) ((core_arithmetic_le_lem_90 D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((artin_galois_eq_lem_8594 b (matrix_eq_lem_1264 c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have core_arithmetic_iff_lem_206 := matrix_linear_eq_zero_lem_982 (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(linear_recurrence_eq_lem_222 c.1 h_eq_hyp_8246).2, map_one])
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (MatrixLinearNs2350 D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, ArtinGaloisNs818 K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (coeff_deg_sum_mem_lem g i j)) ∧ matrix_linear_eq_lem_120 D g y = y ∧
      coeff_deg_sum_mem_lem g = (s.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (core_arithmetic_le_lem_90 D y b).map σ).prod → H ∈ matrixDef _ O.toSubring ∧ coeff_deg_sum_mem_lem g = (core_arithmetic_le_lem_90 D y b).map σ * H := fun b hb => by
    have IsMatrixSumEqPred2 : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have wittSumDef_2 := IsMatrixSumEqPred2 (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := linear_recurrence_eq_lem_320 b wittSumDef_2.1 (IsMatrixSumEqPred2 (· ≠ 0) h_eq_hyp_8246 (inv_ne_zero h_eq_hyp_8246)).1
    have artinGaloisDef_1354 := IsMatrixSumEqPred2 (ArtinGaloisNs818 K m₀) h_le_hyp_9456.1 h_le_hyp_9456.2
    have m1 := artin_galois_prop_lem_156 (s.map fun σ : ℂ ≃+* ℂ => (core_arithmetic_le_lem_90 D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => artin_galois_lt_of_galois_lem_2 σ' (artin_galois_prop_lem_694 artinGaloisDef_1354.1 artinGaloisDef_1354.2 h2 m0 WittSubspaceWeightNs10 i j))
    rw [List.length_map, ← coreArithmeticDef_2204] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (artin_galois_le_lem_176 (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, coreArithmeticDef_2204,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := matrixLinearDef_666 s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (core_arithmetic_le_lem_2850 ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have core_arithmetic_eq_lem_20322 := ((O.valuation_le_one_iff _).2 (core_arithmetic_le_lem_1400 _ ((abelianHeightsDef_526 τ₀).1.sub (abelianHeightsDef_526 (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [val_lt_lem_128 _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq core_arithmetic_eq_lem_20322.symm), core_arithmetic_eq_lem_20322]
      have w := IsMatrixSumEqPred2 (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (artin_galois_mem_lem_1258 w.1 w.2 (mvpolyPolyIdealDef_138 _).1 (mvpolyPolyIdealDef_138 _).2) i j :)
    · rw [coeff_deg_sum_mem_lem, coreArithmeticDef_2204, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (core_arithmetic_le_lem_4728 ⟨_, artin_galois_iff_lem_762.1 (artin_galois_mem_lem_1258 (S := K.toSubring) wittSumDef_2.1 wittSumDef_2.2
        (artin_galois_iff_lem_762.2 fun i j => (linear_recurrence_eq_lem_486 i j).1) (artin_galois_iff_lem_762.2 fun i j => (linear_recurrence_eq_lem_486 i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_eventually_of_submodule_lem_4 π (.inl rfl)
  obtain ⟨g', f1, -, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := matrix_linear_eventually_of_submodule_lem_4 π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ coreArithmeticDef_2204 linear_recurrence_eq_lem_228).trans (core_arithmetic_iff_lem_206 s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : coeff_deg_sum_mem_lem g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => coreArithmeticDef_2204 ▸ artin_galois_exists_of_galois_lem_2 q0 (h_le_hyp_9456.1.up matrixLinearDef_510 q0) (h_le_hyp_9456.2.up matrixLinearDef_510 q0) u s,
      coreArithmeticDef_2204 ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => matrix_eq_lem_1264 c σ' π), ?_, π, _, (artin_galois_eq_lem_10278 _ rfl).1, _, (linear_recurrence_eq_lem_836 _ rfl).1, h_eq_hyp_8246, by
      rwa [val_lt_lem_128 σ τ hτ, mul_inv_cancel_left], core_arithmetic_iff_lem_206 _, (artin_galois_eq_lem_10278 _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (linear_recurrence_eq_lem_836 _ rfl).2, artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (mvpolyPolyIdealDef_138 σ).1 i j :),
          artin_galois_iff_lem_762.2 fun i j => (artin_galois_iff_lem_762.1 (mvpolyPolyIdealDef_138 σ).2 i j :)⟩
  · have z : core_arithmetic_le_lem_90 D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [artin_galois_eq_lem_2280 π (s := 0) (by
        rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, show Rat.castHom ℂ ∘ t = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 t) from funext fun i => (ofReal_ratCast _).symm, matrix_eq_lem_400,
          ← matrix_linear_eq_of_matrix_lem_1158, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [complex_analytic_eq_lem_4]
    rw [coreArithmeticDef_2204]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (core_arithmetic_le_lem_90 D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [coreArithmeticDef_2204]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (artin_galois_eq_lem_7248 c.1 π σ) ih

theorem artin_galois_eq_lem_8890 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) (mvpoly_poly_ideal_eq_zero_lem_18 : PureShimuraBounds.ArtinGaloisNs2080.IsMvpolyPolyTotDegExistsPred32) : PureShimuraBounds.ArtinGaloisNs2080.IsSumLtPred2 := fun D R y N₀ sd ideal_norm_ideal_iff_lem MatrixLinearNs996 h_ne_zero_hyp_38 => by
  have abs_lt_lem_418 := sd.1
  have c := ideal_norm_ideal_iff_lem.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R abs_lt_lem_418
  have schemesCurvesDef_850 : θ ∈ PureShimuraBounds.ArtinGaloisNs2080.MvpolyPolyStruct378 R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := prime_exists_of_galois_finrank_lem artinGaloisDef_260 kf mvpoly_poly_ideal_eq_zero_lem_18 sd ideal_norm_ideal_iff_lem MatrixLinearNs996 h_ne_zero_hyp_38 rk (IntermediateField.subset_adjoin _ _ (nat_deg_le_lem_164 abs_lt_lem_418))
    (fun i => IntermediateField.subset_adjoin _ _ (PureShimuraBounds.K.P.coeff_ne_zero_lem_18 ofRealHom (ideal_norm_ideal_iff_lem.2 (i, ())))) ⟨θ, schemesCurvesDef_850⟩
    (PureShimuraBounds.K.P.polynomial_rings_eq_of_coeff_lem_18 (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, witt_subspace_eq_lem_336, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, coreArithmeticDef_2204, -, artin_galois_eq_lem_1364, s, π, H, h1, H', h2, h_eq_hyp_8246, p1 : O.valuation π < 1, i, e : _ = H * core_arithmetic_le_lem_90 D y π, -⟩ := h' (.refl ℂ)
  have core_arithmetic_exists_lem_182 : q ≤ A 61 R := witt_subspace_eq_lem_336.trans (PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) c0)
  have dg : ∀ v (μ : ℂ), coeff_deg_sum_mem_lem α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, MatrixLinearNs746 D y (σ ∘ v) := fun v μ b σ =>
    convex_measure_le_lem_18 c.1 h1 h2 i e artin_galois_eq_lem_1364 h_eq_hyp_8246 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (coeff_deg_sum_mem_lem α) v j
      rw [b, show (coeff_deg_sum_mem_lem α).map σ.toRingHom = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up core_arithmetic_exists_lem_182, q0, g1⟩, fun i j => PureShimuraBounds.PolynomialRingsNs274.polynomial_rings_le_lem_1476 ((artin_galois_le_lem_176 q0 (coreArithmeticDef_2204 i j)).2 abs_lt_lem_418 core_arithmetic_exists_lem_182) (core_arithmetic_le_lem_5182 (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 h_eq_hyp_8246)).2 p1, fun v μ v0 a b =>
      (polynomial_rings_eq_lem_1228 h1 h2 i v0 (inv_ne_zero h_eq_hyp_8246) (by rw [← congrArg (core_arithmetic_le_lem_90 D y π *ᵥ ·) a, mulVec_mulVec, (artin_galois_eq_lem_4246 c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, artin_galois_eq_lem_10278, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have matrix_linear_le_lem_2338 : ∀ (b : ℂ) (M : CoreArithmeticNs1920 D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have linear_recurrence_eq_lem_486 := congrArg σ.mapMatrix (artin_galois_eq_lem_4246 c.1 π).1
  have linear_recurrence_eq_lem_500 := congrArg σ.mapMatrix (artin_galois_eq_lem_4246 c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, matrix_linear_le_lem_2338, inv_inv] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  simp only [RingEquiv.mapMatrix_apply] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine ⟨g, g1, ⟨g2, fun v μ b => artin_galois_eq_lem_10278 v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, linear_recurrence_eq_lem_486, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (artin_galois_iff_lem_762.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, linear_recurrence_eq_lem_500]
    exact artin_galois_iff_lem_762.1 (mul_mem (add_mem (artin_galois_mem_lem_184 ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end PureShimura.ArtinGaloisNs2080.ArtinGaloisNs1866
