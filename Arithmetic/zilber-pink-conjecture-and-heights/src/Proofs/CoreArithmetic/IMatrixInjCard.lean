import Proofs.CombinatoricsGraph.IDerivEq116
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.IInjCardNorm
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_5826 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_334 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G.I
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open NormedSpace (exp)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836)
open scoped N.CoreArithmeticNs3758
open Complex hiding exp
open P (mvpoly_poly_coeff_le_lem_62 core_arithmetic_mem_lem_812)
open B (MatrixLinearNs2450 MatrixLinearNs1568 abs_eq_lem_82 combinatoricsGraphDef_342)
variable {D : PolynomialRingsNs280} {T : ℝ} {x : IsPolynomialRingsEqPred490 D.n ℝ} {P : matrixLinearDef_768 D.n} {F F' : CoreArithmeticNs1920 D.n ℝ}
theorem matrix_inj_card_exists_lem_2 (z : MatrixLinearNs180) (n ν j : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 ν).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 j))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 10) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) (T N m : ℕ) x P (u : Fin m → IsPolynomialRingsEqPred490 D.n ℤ), D.n ≤ n → N ≤ n →
    Fintype.card (Fin N → Fin D.n) ≤ ν → MatrixLinearNs1958 D x P T → (∀ i, euclid_norm_eq_lem_8 D x (card_iff_lem_18 (u i)) ≤ T ^ j) →
    ∃ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ), d ≤ ν ∧ ArtinGaloisNs2372 (W.map (Int.castRingHom ℝ) * rho (Fin N) (artinGaloisDef_1108 ℝ P)) (T ^ c) ∧
      (∀ e : Fin m × IsPolynomialRingsEqPred490 D.n ℤ, W * ConvexMeasureNs736 D.L (Fin N) ℤ (u e.1) e.2 = 0) ∧ Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧
      ∀ w, (∀ e : Fin m × IsPolynomialRingsEqPred490 D.n ℤ, w ᵥ* (ConvexMeasureNs736 D.L (Fin N) ℤ (u e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ) := by
  obtain ⟨c, z⟩ := matrix_linear_exists_of_matrix_inj_lem z ν
  refine ⟨(n + (j + 1 + 1 + complexAnalyticDef_42 n) + 1 + 1 + 1) * c, fun D T N m x P u l l' l'' s q => ?_⟩
  have t := s.2.1
  have C := matrix_linear_le_lem_368 s.1
  obtain ⟨d, W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := z _ _ (fun e : Fin m × Fin D.n => rho (Fin N) P⁻¹.1 *
      (ConvexMeasureNs736 D.L (Fin N) ℤ (u e.1) (P.1ᵀ e.2) * rho (Fin N) P.1)) (T ^ (n + (j + 1 + 1 + complexAnalyticDef_42 n) + 1 + 1)) l'' fun e I J => by
    have k := artin_galois_le_lem_212 t (matrix_linear_eq_zero_lem_976 x _ ▸ q e.1) (s.mvpoly_poly_eq_lem e.2) (C.complex_analytic_le_lem_20 _)
    have linear_recurrence_eq_lem_486 := matrix_card_abs_exists_lem (κ := Fin N) (X := artinGaloisDef_1108 ℝ P⁻¹ * (ad D.L ℝ ⁅card_iff_lem_18 (u e.1), combinatoricsGraphDef_40 P e.2⁆ * artinGaloisDef_1108 ℝ P)) (fun a b => matrixLinearDef_184 t (by
      rw [artinGaloisDef_934, ← mulVec_mulVec, ← mvpoly_poly_eq_lem_456]
      exact s.mvpolyPolySuppDef_10 l ((C.mvpoly_poly_lin_indep_le_lem _ _).trans (artin_galois_le_lem_212 t ((C.mvpoly_poly_lin_indep_le_lem _ _).trans k) (s.mvpoly_poly_eq_lem b) (C.complex_analytic_le_lem_20 _))) a) le_rfl) I J
    replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans (artin_galois_le_lem_212 t (matrix_linear_le_lem_1394 ((Fintype.card_fin N).trans_le l') t) le_rfl (by positivity))
    have linear_recurrence_eq_lem_500 := (mul_le_of_le_one_right (abs_nonneg _) (matrix_card_lt_lem I J)).trans (matrixLinearDef_184 t (j := n + (j + 1 + 1 + complexAnalyticDef_42 n) + 1) ((C.matrix_linear_eq_lem_6312 _ _).trans k)
      (by omega))
    have r : ∀ v : IsPolynomialRingsEqPred490 D.n ℤ, Int.castRingHom ℝ ∘ v = card_iff_lem_18 v := fun v => funext fun i => (matrix_eq_lem_2058 v i).symm
    rw [← Int.cast_le (R := ℝ), Int.cast_abs, Int.cast_natCast, Nat.cast_pow]
    change |(Matrix.map _ (Int.castRingHom ℝ)) I J| ≤ _
    rw [Matrix.map_mul, Matrix.map_mul, mvpoly_poly_eq_lem_1212, mvpoly_poly_eq_lem_1212, core_arithmetic_eq_lem_13012, r, r, ← matrix_linear_mem_lem_56, ConvexMeasureNs736, LinearMap.mk₂_apply, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← matrix_lt_lem_54 (g := P.1.map (Int.castRingHom ℝ)) (x' := ad D.L ℝ (_ *ᵥ _)) ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) (matrix_linear_eq_lem_8980 P).1).trans (one_mul _))), mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc,
      mul_eq_one_comm.1 (artin_galois_eq_zero_lem_558 ℝ N P), one_mul, two_smul]
    exact (abs_add_le _ _).trans (core_arithmetic_eq_lem_14088 t ((abs_add_le _ _).trans (core_arithmetic_eq_lem_14088 t linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_486)) ((abs_mul _ _).trans_le linear_recurrence_eq_lem_500))
  have core_arithmetic_le_lem_4728 : rho (Fin N) P.1 * rho (Fin N) P⁻¹.1 = 1 := by rw [← matrix_eq_lem_1748, P.mul_inv, abelian_heights_eq_zero_lem_150]
  refine ⟨d, W * rho (Fin N) P⁻¹.1, abelianHeightsDef_260, fun a b => ?_, fun e => ?_, matrix_exists_lem_128 complexAnalyticDef_66 _, fun w k => ?_⟩
  · rw [Matrix.map_mul, mvpoly_poly_eq_lem_1212, Matrix.mul_assoc, show _ * rho (Fin N) (artinGaloisDef_1108 ℝ P) = 1 from artin_galois_eq_zero_lem_558 ℝ N P⁻¹, Matrix.mul_one, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (core_arithmetic_eq_lem_14088 t le_rfl (t.trans (le_self_pow₀ (by linarith) (by omega)))) c)
    rw [map_apply, eq_intCast]
    exact_mod_cast complexAnalyticDef_38 a b
  · rw [← one_mulVec e.2, ← P.mul_inv, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum, map_sum, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrArg (· * rho (Fin N) P⁻¹.1) (complexAnalyticDef_128 (e.1, i))
    simp only [Matrix.mul_assoc, core_arithmetic_le_lem_4728, mul_one, Matrix.zero_mul] at this
    rw [map_smul, Matrix.mul_smul, Matrix.mul_assoc, this, smul_zero]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_le_hyp_11112 (w ᵥ* rho (Fin N) (P.1.map (Int.castRingHom ℂ))) fun e => by
    rw [Matrix.map_mul, Matrix.map_mul, mvpoly_poly_eq_lem_1212, vecMul_vecMul, ← mul_assoc, artin_galois_eq_zero_lem_558, one_mul, ← vecMul_vecMul, k (e.1, _), zero_vecMul]
  exact ⟨v, by rw [Matrix.map_mul, mvpoly_poly_eq_lem_1212, ← vecMul_vecMul, ← core_arithmetic_eq_lem_15176, vecMul_vecMul, artin_galois_eq_zero_lem_558, vecMul_one]⟩
theorem matrix_card_ne_zero_lem_2 (nu : MatrixLinearNs1174) (n ν c : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 ν).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (a : ℕ) => PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 ν).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 c))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (e : ℕ) => ∀ (D : PolynomialRingsNs280) (T : ℝ) x P (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℝ),
    D.n ≤ n → N ≤ n → Fintype.card (Fin N → Fin D.n) ≤ ν → d ≤ ν → d ≠ 0 → MatrixLinearNs1958 D x P T → ArtinGaloisNs2372 (W * rho (Fin N) (artinGaloisDef_1108 ℝ P)) (T ^ c) →
    ∀ (Z : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (F p k : CoreArithmeticNs1920 D.n ℝ) (L : Matrix (Fin N → Fin D.n) (Fin N → Fin D.n) ℝ) (R : CoreArithmeticNs1920 d ℂ) (ℓ σ j G : ℝ), ∀ y ∈ D.X,
      (∀ j, 𝐐[D, y] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) → ArtinGaloisNs2372 L ℓ → 0 ≤ ℓ → 0 < G → 0 < σ → CoreArithmeticNs1730 D p → CoreArithmeticNs1730 D k → k *ᵥ y = x →
      R.det ^ 2 = 1 → Function.Injective (Z.map (Int.castRingHom ℂ)).vecMul →
      Z.map (Int.castRingHom ℝ) = σ • (W * rho (Fin N) p * rho (Fin N) F * L) →
      Z.map (Int.castRingHom ℂ) = (σ : ℂ) • (R * Matrix.map (W * rho (Fin N) k * rho (Fin N) F * L) ofRealHom) →
      j ^ 2 * CoreArithmeticNs3740.rho D (p *ᵥ y) x = σ ^ 2 * G →
        T ≤ T ^ a * ℓ ^ 2 / G * j ^ 2 ∧ ArtinGaloisNs2372 (Z.map (Int.castRingHom ℝ)) ((T ^ a * ℓ ^ 2 / G * j ^ 2) ^ (e + 1)) := by
  obtain ⟨c₀, c0, nu⟩ := nu n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun i => ν + (ν + c + i * n) := ⟨_, rfl⟩
  have h_eq_hyp_5898 : ∀ i, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (ν + (ν + c + i * n))) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (b i)) 0 := fun i => PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq (congrFun hb i)
  refine ⟨ν + b (complexAnalyticDef_42 n) + b (complexAnalyticDef_42 n) + ν.factorial + 1, b ((c₀ + 1 + 1) * c₀ + complexAnalyticDef_42 n),
    fun D T x P N d W l l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 d0 s w Z F p k L R ℓ σ j G y m hF hL convexMeasureDef_642 MatrixLinearNs1222 h_step_hyp_7516 IsMvpolyPolyCoeffEventuallyPred rk mvpolyPolyDef_862 hR core_arithmetic_eq_of_matrix_lem_184 e1 e2 matrix_linear_eq_lem_9940 => ?_⟩
  have t := s.2.1
  have core_arithmetic_lt_lem_330 : ∀ g (u : ℝ) i, CoreArithmeticNs1730 D g → T ≤ u → (∀ j, 𝐐[D, g *ᵥ y] (mvpoly_poly_tot_deg_le_lem_236 P j) (mvpoly_poly_tot_deg_le_lem_236 P j) ≤ u ^ i) →
      ArtinGaloisNs2372 (W * rho (Fin N) g * rho (Fin N) F * L) (u ^ b i * ℓ) := fun g u i r v q => by
    have core_arithmetic_eq_lem_20322 := t.trans v
    have := deriv_eq_lem_116 core_arithmetic_eq_lem_20322 sqrtNormIntegralDef (fun a b => (w a b).trans (pow_le_pow_left₀ (by linarith) v c)) (combinatorics_graph_prop_of_matrix_lem_4 core_arithmetic_eq_lem_20322 l1 (A := artinGaloisDef_1108 ℝ P⁻¹ * (g * F))
      fun a b => matrixLinearDef_184 core_arithmetic_eq_lem_20322 (by
        rw [artinGaloisDef_934, ← mulVec_mulVec]
        exact (mvpolyPolySuppDef_10 (r.2 y m) _ a).trans (by rw [matrix_linear_exists_lem_320 r.1, hF, one_mul]; exact q a)) le_rfl) (by positivity)
    rw [← pow_add, Matrix.mul_assoc, ← matrix_eq_lem_1748, ← mul_assoc, (matrix_linear_eq_lem_8980 P).1, one_mul, matrix_eq_lem_1748, ← Matrix.mul_assoc] at this
    exact hb ▸ deriv_eq_lem_116 core_arithmetic_eq_lem_20322 sqrtNormIntegralDef this hL convexMeasureDef_642
  have linear_recurrence_eq_lem_486 := card_le_of_matrix_det_lem_4 d0 Z core_arithmetic_eq_of_matrix_lem_184 hR (core_arithmetic_lt_lem_330 k T _ rk le_rfl (mvpolyPolyDef_862 ▸ (s.det_sum_exists_lem l).2)) e2
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left (artin_galois_le_lem_212 t (artin_galois_le_lem_212 t (artin_galois_le_lem_212 t (matrix_linear_le_lem_1394 sqrtNormIntegralDef t) (le_refl (T ^ b (complexAnalyticDef_42 n))) (by positivity))
    (le_refl (T ^ b (complexAnalyticDef_42 n))) (by positivity)) (matrix_linear_le_lem_1394 (Nat.factorial_le core_arithmetic_le_lem_1308) t) (by positivity)) (sq_nonneg (σ * ℓ))
  replace linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_486.trans_eq (by ring)).trans linear_recurrence_eq_lem_500
  obtain ⟨abelianHeightsDef_526, r1, -, r2, -⟩ := nu D l _ (IsMvpolyPolyCoeffEventuallyPred.2 y m) x s.1
  have q0 : 0 ≤ derivDef_10 D x (p *ᵥ y) := (matrix_linear_eq_zero_lem_976 _ _).ge.trans' ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _)
  have a1 : 1 ≤ T ^ (ν + b (complexAnalyticDef_42 n) + b (complexAnalyticDef_42 n) + ν.factorial) := one_le_pow₀ (by linarith)
  rw [pow_succ T]
  generalize T ^ (ν + b (complexAnalyticDef_42 n) + b (complexAnalyticDef_42 n) + ν.factorial) = A, CoreArithmeticNs3740.rho D (p *ᵥ y) x = ρ, derivDef_10 D x (p *ᵥ y) = δ at *
  obtain ⟨u, hu⟩ : ∃ u, u = A * T * ℓ ^ 2 / G * j ^ 2 := ⟨_, rfl⟩
  try have h_eq_hyp_5898 := PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958.eq hu
  have linear_recurrence_eq_lem_320 : u * ρ = T * ((σ * ℓ) ^ 2 * A) := by rw [hu, mul_assoc, matrix_linear_eq_lem_9940]; field_simp
  have linear_recurrence_eq_lem_844 : u * ρ ≤ u := mul_le_of_le_one_right (by rw [hu]; positivity) ((le_mul_of_one_le_right abelianHeightsDef_526.le
    (le_add_of_nonneg_right (by positivity))).trans r1)
  have linear_recurrence_eq_lem_372 : T ≤ u * ρ := linear_recurrence_eq_lem_320 ▸ le_mul_of_one_le_right (by linarith) linear_recurrence_eq_lem_500
  have v := linear_recurrence_eq_lem_372.trans linear_recurrence_eq_lem_844
  have core_arithmetic_eq_lem_20322 := t.trans v
  have core_arithmetic_le_of_matrix_zmod_lem : (σ * ℓ) ^ 2 ≤ u ^ 1 := by nlinarith [le_mul_of_one_le_right (sq_nonneg (σ * ℓ)) a1]
  have core_arithmetic_eq_lem_21820 : δ / c₀ ≤ u ^ 1 := le_of_mul_le_mul_left (by linarith) abelianHeightsDef_526
  rw [div_le_iff₀' (Nat.cast_pos.2 c0)] at core_arithmetic_eq_lem_21820
  have core_arithmetic_eq_lem_17608 := core_arithmetic_eq_lem_14088 core_arithmetic_eq_lem_20322 (one_le_pow₀ (by linarith)) ((le_abs_self _).trans (matrixLinearDef_184 core_arithmetic_eq_lem_20322 ((Real.sq_sqrt q0).trans_le (core_arithmetic_eq_lem_21820.trans
    (artin_galois_le_lem_212 core_arithmetic_eq_lem_20322 (matrix_linear_le_lem_1394 le_rfl core_arithmetic_eq_lem_20322) le_rfl (by positivity)))) le_rfl))
  rw [← hu, e1]
  refine ⟨v, fun a i => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h_step_hyp_7516]
  refine (mul_le_mul_of_nonneg_left (core_arithmetic_lt_lem_330 p u _ IsMvpolyPolyCoeffEventuallyPred v (fun j => (matrix_linear_eq_zero_lem_976 _ _).ge.trans ((r2 _).trans (artin_galois_le_lem_212 core_arithmetic_eq_lem_20322 ((pow_le_pow_left₀
    (by positivity) core_arithmetic_eq_lem_17608 _).trans_eq (pow_mul _ _ _).symm) ((matrix_linear_eq_zero_lem_976 _ _).trans_le (((s.det_sum_exists_lem l).2 j).trans (pow_le_pow_left₀ (by linarith) v _)))
      ((matrix_linear_eq_zero_lem_976 _ _).ge.trans' ((matrix_linear_le_lem_368 s.1).complex_analytic_le_lem_20 _))))) a i) h_step_hyp_7516.le).trans ((mul_left_comm _ _ _).trans_le ?_)
  exact artin_galois_le_lem_212 core_arithmetic_eq_lem_20322 le_rfl ((le_abs_self _).trans (matrixLinearDef_184 core_arithmetic_eq_lem_20322 core_arithmetic_le_of_matrix_zmod_lem le_rfl)) (by positivity)
end PureShimura.CombinatoricsGraphNs1064.G.I
