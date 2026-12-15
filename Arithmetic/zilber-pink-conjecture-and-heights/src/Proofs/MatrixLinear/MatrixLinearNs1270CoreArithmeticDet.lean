import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial Polynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
variable {D : PolynomialRingsNs280} {g : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {U : MatrixLinearNs1520 D.n} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {τ : ArtinGaloisNs1088 g} {i : AbelianHeightsNs14 g ℚ}
  {c c₁ c₂ c₃ : CoreArithmeticNs3204 y U ρ i}

theorem core_arithmetic_prop_of_det_lem (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (red : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (s1 : MatrixLinearNs2372.ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : MatrixLinearNs2372.PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2)
    (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (complex_analytic_eq_lem_432 : IsCoreArithmeticEqPred2504) (r1 : IsMatrixLinearEqPred1190) (core_arithmetic_eq_lem_20322 : IsMatrixLinearEqPred82) (convexMeasureDef_662 : IsCardExistsPred140) (gp : IsPolynomialRingsIffPred) (is : CardStruct2)
    (bp : MatrixLinearNs1156) (S : WittSubspaceNs1120) (val_lt_lem_128 : IsPolyIdealAbsExistsPred S) : IsFinrankCardExistsPred12 S := fun D g => by
  classical
  obtain ⟨m, convexMeasureDef_662⟩ := convexMeasureDef_662 D g
  dsimp only at convexMeasureDef_662
  generalize 4 * Fintype.card (artinGaloisDef_1040 g) = G at convexMeasureDef_662
  obtain ⟨a, gp⟩ := gp D G
  obtain ⟨b, is⟩ := is D G
  obtain ⟨c, bp⟩ := bp D G
  obtain ⟨d, val_lt_lem_128⟩ := val_lt_lem_128 D G
  obtain ⟨e, matrix_linear_le_lem_368⟩ := count_2 l1 sqrtNormIntegralDef red s1 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 G
  obtain ⟨f, fl⟩ := artin_galois_exists_of_finrank_card_lem l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 G
  obtain ⟨C, hC⟩ : ∃ C, C = f * d * b * (c + 1) ^ (a.factorial * m).primeFactors.card * (2 * c.factorial) ^ e := ⟨_, rfl⟩
  refine ⟨G + m + (c + 1) + (e + C), fun y k U N ρ τ i r hk un cr deriv_norm_integral_le_lem_2 => ?_⟩
  have m0 : 0 < m := let ⟨_, _, _, h, _⟩ := convexMeasureDef_662 y U ρ τ i un 1 one_pos; h.pos
  have M0 := mul_pos (mul_pos a.factorial_pos m0) deriv_norm_integral_le_lem_2.1
  obtain ⟨ρ, τ, i, h, h_step_hyp_3552⟩ := convexMeasureDef_662 y U ρ τ i un _ M0
  have z := (r1 D G).choose_spec y U ρ τ i h.un
  obtain ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, val_lt_lem_128⟩ := val_lt_lem_128 y U ρ τ i h.un k hk
  obtain ⟨F, hF⟩ := is y U ρ τ i h.un
  choose F' hF' using fun l : (a.factorial * m * N).primeFactors =>
    (@bp y U ρ τ i m _ h l ⟨Nat.prime_of_mem_primeFactors l.2⟩ (Nat.dvd_of_mem_primeFactors l.2)).1
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Nat.exists_infinite_primes (a.factorial * m * N + 1)
  have := Fact.mk core_arithmetic_exists_lem_182
  obtain ⟨T, t1, t2⟩ := card_le_of_mvpoly_poly_lem_20 (fun _ => True) (fun x v => (F x, fun l => F' l x) = v) (fun x t => ∃ γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint G, MatrixLinearNs2372.arithmeticAction γ.1 x.τ = t)
    (P := fun _ => True) ⟨.univ, le_rfl, fun v _ => Finset.mem_univ v⟩ (fun x _ => ⟨_, trivial, rfl⟩) fun c₁ _ _ p =>
      (matrix_linear_le_lem_368 _ (mul_pos c.factorial_pos (mul_pos two_pos cr.1)) _ c₁.re.2.1).imp fun T t => ⟨t.1, fun c₂ s => by
        obtain ⟨s, s'⟩ := Prod.ext_iff.1 (p.trans s.2.symm)
        obtain ⟨⟨u, u1⟩, h_le_hyp_5392⟩ := hF _ _ s
        obtain ⟨γ, w⟩ := t.2 _ c₂.re.2.1 ⟨IsSumEqZeroPred24 c₁ c₂ ℚ, ⟨u, u1, u.isUnit⟩, h_le_hyp_5392, fun T coreArithmeticDef_1264 => by
          obtain ⟨φ, p, -⟩ := gp y U ρ τ i m _ N h deriv_norm_integral_le_lem_2 c₁ c₂ q (Nat.not_dvd_of_pos_of_lt M0 witt_subspace_eq_lem_336) T coreArithmeticDef_1264
          refine ⟨φ, p.1, matrix_linear_eq_of_matrix_prime_lem_12 fun l hl => (em (l ∣ a.factorial * m * N)).elim (fun v => (bp y U ρ τ i m _ h l v).2 _
            ((core_arithmetic_eq_lem_20322 D G).choose_spec y U ρ τ i h.un r (h_step_hyp_3552 r cr)) c₁ c₂ T φ (hF' ⟨l, Nat.mem_primeFactors.2 ⟨hl.1, v, M0.ne'⟩⟩ _ _
              (congrFun s' _) ⟨u, u1⟩) coreArithmeticDef_1264 p) fun v => ?_, fun ψ v => p.2 _ (MatrixLinearNs442.matrix_linear_le_lem_12 z v)⟩
          obtain ⟨φ', p', w⟩ := gp y U ρ τ i m _ N h deriv_norm_integral_le_lem_2 c₁ c₂ l v T coreArithmeticDef_1264
          have o : MatrixLinearNs442 c₁ c₂ (φ - φ') := (IsSumEqZeroPred24 c₁ c₂ ℚ).sub_mem p.1 p'.1
          rw [sub_eq_zero.1 (core_arithmetic_eq_lem_23236 ((matrix_linear_eq_zero_of_matrix_lem_72 ((l1 G).1 _ c₁.re.2.1).2.2.1 ((l1 G).1 _ c₂.re.2.1).2.2.1
            (matrix_linear_eq_lem_5886 l1 c₁.re.2.1 c₂.re.2.1 (h_le_hyp_5392 _ o)) (by
              rw [← matrix_mem_lem_208, ← map_mul, matrix_eq_lem_108, mul_sub, trace_sub, p.2 _ (o.matrix_linear_le_lem_12 z), p'.2 _ (o.matrix_linear_le_lem_12 z), sub_self,
                Rat.cast_zero])).trans (map_zero _).symm)), matrix_iff_lem_102, Rat.cast_natCast]
          exact core_arithmetic_eq_lem_11990 (natCast_mem _ _) w⟩
        exact ⟨_, w, γ, rfl⟩⟩
  obtain ⟨k', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := fl k₁ τ T linear_recurrence_eq_lem_500 fun σ s => by
    obtain ⟨x, v, w⟩ := val_lt_lem_128 σ s
    obtain ⟨_, p, γ, rfl⟩ := t2 x trivial
    exact ⟨_, v, γ, w, p⟩
  refine ⟨G, by omega, ρ, τ, i, k', h.un, linear_recurrence_eq_lem_486.trans mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68.trans ?_, fun x p => ?_,
    fun σ u s w => (prop_fld_1064 σ s).imp fun v p => ⟨p.1, p.2, complex_analytic_eq_lem_432 S D G U ρ σ y u τ v h.un.1 w p.1 p.2⟩⟩
  swap
  · obtain ⟨n, hn⟩ := Nat.dvd_factorial m0 (show m ≤ G + m + (c + 1) + (e + C) by omega)
    refine (matrix_linear_eq_of_matrix_prime_lem_12 fun l _ => ?_).ex
    rw [matrix_iff_lem_102, Rat.cast_natCast, hn, mul_comm m, Nat.cast_mul, mul_smul]
    exact core_arithmetic_eq_lem_11990 (natCast_mem _ n) (h.int l _ (.inr ⟨_, ⟨Submodule.subset_span ⟨_, p, rfl⟩, fun j => by
      simp only [submoduleDef_248, Rat.cast_intCast]; exact intCast_mem _ _⟩, congrArg _ (matrix_eq_lem_1150 ρ _ _)⟩))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Fintype.card_coe,
    Nat.primeFactors_mul (mul_pos a.factorial_pos m0).ne' deriv_norm_integral_le_lem_2.1.ne'] at t1
  have : C ≤ (r + 2) ^ C := (Nat.lt_pow_self (by omega)).le
  calc _ ≤ f * (d * Module.finrank ℚ k) * (b * (c + 1) ^ ((a.factorial * m).primeFactors.card + N.primeFactors.card) *
        (2 * c.factorial * (r + 2)) ^ e) := by
        gcongr
        refine t1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left c.le_succ _).trans
          (Nat.pow_le_pow_right c.succ_pos (Finset.card_union_le _ _)))) (Nat.pow_le_pow_left ?_ _))
        nlinarith [c.factorial_pos]
    _ = Module.finrank ℚ k * (c + 1) ^ N.primeFactors.card * ((r + 2) ^ e * C) := by rw [hC, mul_pow _ (r + 2)]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ((Nat.mul_le_mul_left _ this).trans
        ((pow_add (r + 2) e C).ge.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))))

end PureShimura.MatrixLinearNs1270
