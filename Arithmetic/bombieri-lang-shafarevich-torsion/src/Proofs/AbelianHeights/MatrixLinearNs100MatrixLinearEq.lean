import Proofs.AbelianHeights.CanonicalHeightsConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs2802Lift
import Proofs.AbelianHeights.ArtinGaloisNs2700ComplexAnalytic130
import Proofs.CoreArithmetic.MatrixLinearNs100CoreArithmeticEq
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.MatrixLinearNs100
open Module NumberField
open Arithmetic2.AbelianHeights (AbelianVariety AbelianHeightsNs168)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (he : CanonicalHeights.wittDef) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) : IsSubmoduleLtPred2 fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), ArtinGaloisNs2104 (PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R → L), CoreArithmeticNs2522.PolynomialRingsRepresentsNs i y (CoreArithmeticNs2522.matrixMatrixDef_44 R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ finrankDef_12 R H idealSubmoduleDef L _ _ i y hy
  obtain ⟨κ, h_ne_zero_hyp_520, hy⟩ := hy
  obtain ⟨j, hj⟩ := CoreArithmeticNs2802.artinGaloisDef_1196 e i
  have witt_eq_of_prime_lem_20 : ∀ b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R, CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b = PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 b) := fun b =>
    Prod.ext (funext fun i => by simp [CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072]) (funext fun i => by simp [CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072])
  have eq : ∀ b, κ * i (y b) = CoreArithmeticNs1168.K.CoreArithmeticNs1748 W (CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R)
  have val : ∀ b, PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ ((1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm (σ b))) 0 = 1 * θ (PolynomialRingsNs410.polynomialRingsDef_1072 b) := fun b => by
    have p0 : PolynomialRingsNs410.polynomialRingsDef_1072 (0 : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [PolynomialRingsNs410.polynomialRingsDef_1072]) (funext fun i => by simp [PolynomialRingsNs410.polynomialRingsDef_1072])
    have e0 : ε 0 = 1 := e.injective (by rw [finrankDef_12.ex]; simp [CoreArithmeticNs1168.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 b = PolynomialRingsNs410.polynomialRingsDef_1072 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : PolynomialRingsNs410.IsMatrixSumEqPred2 0 (PolynomialRingsNs410.polynomialRingsDef_1072 b) = 0 := by simp [PolynomialRingsNs410.IsMatrixSumEqPred2]
    rw [σ.symm_apply_apply, PolynomialRingsNs410.polynomialRingsDef_1212, p0, e1, add_zero, e2, e0]
  have hz : CanonicalHeights.ht (fun b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R => θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) ≤ H :=
    ((hk (Fin n × CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4) _ (fun p => PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ ((1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm p.1)) p.2) fun b => θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (idealSubmoduleDef n fun k => (1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm k))
  have hy' : CanonicalHeights.ht (j ∘ y) ≤ H := by
    rcases CoreArithmeticNs2802.matrix_linear_eq_of_matrix_lem_4 e (y := j ∘ y) (z := fun b => θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) (c := c) h_ne_zero_hyp_520
      (fun b => by rw [Function.comp_apply, hj, eq, witt_eq_of_prime_lem_20, finrankDef_12.mvpolyPolyDef_720]; try ring) with q | q
    · exact ((hk _ _ (fun b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R => θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : Ground} [NumberField K] {A : AbelianVariety K} {ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : Arithmetic2.AbelianHeights.RelativeForm.WittSubspaceNs884 K A ω H) : Arithmetic2.AbelianHeights.RelativeForm.WittSubspaceNs884 K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end CanonicalHeights.P.MatrixLinearNs100

open Module NumberField CanonicalHeights.P.MatrixLinearNs100 in
theorem CanonicalHeights.P.rel (core_arithmetic_eq_lem_8572 : CanonicalHeights.IsPrimeExistsPred98) (artin_galois_eq_lem_9762 : CanonicalHeights.IsPrimeSpectrumIdealDiscrLePred2) (abelian_heights_prop_lem_224 : CanonicalHeights.IsLogHeightFinrankLogExistsPred) (polynomial_rings_iff_lem_290 : CanonicalHeights.IsPolynomialRingsExistsPred364) (schemes_curves_prop_lem_558 : CanonicalHeights.IsFinrankAbsNeZeroPred) (schemes_curves_prop_lem_1272 : CanonicalHeights.IsPrimeSpectrumIdealNormIdealExistsPred42) (abelian_heights_prop_lem_360 : CanonicalHeights.IsAbelianHeightsNeZeroPred32) (can : CanonicalHeights.IsAbelianHeightsEqPred958)
    (reg : CanonicalHeights.LinIndepAbsStruct) (core_arithmetic_exists_lem_1146 : CanonicalHeights.IsAbelianHeightsNeZeroPred38) (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (core_arithmetic_eq_lem_20880 : CanonicalHeights.IsSchemesCurvesLePred18) (he : CanonicalHeights.wittDef) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrix_linear_nonempty_lem_12 : CanonicalHeights.IsPolynomialRingsExistsPred100) (artin_galois_exists_lem_806 : CanonicalHeights.IsArtinGaloisExistsPred554)
    (fd : CoreArithmeticNs2522.RelativeForm.IsAbelianHeightsExistsPred58) : CanonicalHeights.MvpolyPolyStruct108 := by
  intro h_step_hyp_33676 abelian_heights_eq_lem_3072 K _ A m c matrixLinearDef_936
  obtain ⟨s, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := core_arithmetic_eq_lem_8572 K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero matrixLinearDef_936
  have M0 : 0 < convex_measure_le_lem_54 (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z matrix_linear_ne_zero_lem_38 M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, mvpoly_poly_exists_lem_76⟩ := @abelian_heights_prop_lem_224 s.e.toAlgebra _ _ s.k _ z matrix_linear_ne_zero_lem_38 M0.ne' dvd_rfl f free
  have rep := z.core_arithmetic_prop_of_matrix_lem_110
  rw [matrix_linear_mem_lem_1776] at free dep law mvpoly_poly_exists_lem_76 rep
  obtain ⟨IsNormLePred22⟩ := polynomial_rings_iff_lem_290 K A m c s f n n0 free dep law mvpoly_poly_exists_lem_76
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := matrix_linear_nonempty_lem_12 _ s.e s.W s.κ s.ε s.θ s.finrankDef_12
  obtain ⟨Z, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96, h_eq_hyp_5448, h_step_hyp_39538, h_le_hyp_4206, h_finrank_eq_hyp_6⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 core_arithmetic_eq_lem_17394.1 core_arithmetic_eq_lem_17394.2.1 core_arithmetic_eq_lem_17394.2.2.1 core_arithmetic_eq_lem_17394.2.2.2.2.1 gp d0 s.fd.2
    (artin_galois_exists_lem_806 K A m c s T x τ ρ pt matrixLinearDef_936).le.1 (ArtinGaloisNs2700.abelian_heights_le_lem_112 A.dim) ((core_arithmetic_eq_lem_20880 A.dim).1 gp).2.1 ((core_arithmetic_eq_lem_20880 A.dim).2 _ d0)
  have last : ∀ t : ℝ, CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := schemes_curves_prop_lem_558 K A m c s matrixLinearDef_936 t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := schemes_curves_prop_lem_1272 K A m c s matrixLinearDef_936 t _ t0 G J
    have polynomial_rings_exists_of_coeff_lem_6 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have supp_coeff_eq_lem_16 := artin_galois_eq_lem_9762 K s.k (convex_measure_le_lem_54 (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => polynomial_rings_exists_of_coeff_lem_6 w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := ArtinGaloisNs2700.norm_lt_of_prime_lem e
        have h_step_hyp_39778 : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have deriv_norm_integral_le_lem_2 : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have witt_subspace_eq_lem_336 : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at witt_subspace_eq_lem_336
          exact lt_irrefl _ witt_subspace_eq_lem_336
        exact matrix_linear_mem_lem_616 (galois_mem_lem_4 le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w h_step_hyp_39778 γ hγ ⟨p, hp, e, h1, h2⟩ n P (deriv_norm_integral_le_lem_2 n a) b) fun n ζ a b =>
            core_arithmetic_eq_lem_15304 v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@h_step_hyp_33676 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n IsNormLePred22 matrixLinearDef_936 ω _ r (abelian_heights_prop_lem_360 K A m c s matrixLinearDef_936 _ J ω r))⟩
    exact fin core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96 h_eq_hyp_5448 h_step_hyp_39538 h_le_hyp_4206 h_finrank_eq_hyp_6 t0 a1 g2 (log_sum_prod_le_lem_2 S (fun w => Ideal.absNorm w.asIdeal) polynomial_rings_exists_of_coeff_lem_6 M0) supp_coeff_eq_lem_16
      (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 he hk _ s.e s.W s.κ s.ε s.θ s.finrankDef_12 _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (core_arithmetic_exists_lem_1146 K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.abelianHeightsDef_12 P))
  · obtain ⟨-, t, N, MatrixLinearNs996, b, h⟩ := reg _ c.abelianHeightsDef_12 _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (abelian_heights_eq_lem_3072 K A m c).1 l
    obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := last t (core_arithmetic_exists_lem_1146 K A _ _ N MatrixLinearNs996 (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨matrix_linear_le_lem_2040.trans b, fun ω q => mono b (polynomial_rings_le_lem_1078 ω q)⟩
