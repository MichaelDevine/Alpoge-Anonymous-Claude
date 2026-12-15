import Proofs.MatrixLinear.IMatrixLinear28

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G.I
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open NormedSpace (exp)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836)
open scoped N.CoreArithmeticNs3758
open Complex hiding exp
theorem matrix_linear_mem_lem_2622 (cn : IsDiffAbsExistsPred) {D : PolynomialRingsNs280} : matrixMatrixDef_4 D D.y₀ = 1 := by rw [matrixMatrixDef_4, A.norm_mem_lem_10 cn P.mvpoly_poly_coeff_le_lem_62, norm_one]
theorem matrix_linear_eq_lem_7304 (cn : IsDiffAbsExistsPred) {D : PolynomialRingsNs280} {g u} (a : CoreArithmeticNs1730 D g) (m : u ∈ D.X) : CoreArithmeticNs3740.rho D (g *ᵥ u) (g *ᵥ D.y₀) = matrixMatrixDef_4 D u := by
  have k := congrArg norm (A.core_arithmetic_eq_lem_17360 a m P.mvpoly_poly_coeff_le_lem_62)
  have linear_recurrence_eq_lem_486 := A.matrix_norm_eq_lem_10 a m
  have linear_recurrence_eq_lem_500 := A.matrix_norm_eq_lem_10 a P.mvpoly_poly_coeff_le_lem_62
  rw [A.norm_mem_lem_10 cn m, norm_mul, norm_mul, norm_star, norm_one] at k
  rw [matrix_linear_mem_lem_2622 cn] at linear_recurrence_eq_lem_500
  rw [CoreArithmeticNs3740.rho, div_eq_iff (pow_ne_zero _ fun z => by simp [z] at k), ← linear_recurrence_eq_lem_486]
  generalize ‖D.detDef_26 _ (g *ᵥ u)‖ = j, ‖IsCardProdExistsPred12 D g u‖ = a, ‖IsCardProdExistsPred12 D g D.y₀‖ = b, matrixMatrixDef_4 D (g *ᵥ u) = p, matrixMatrixDef_4 D (g *ᵥ D.y₀) = q at k linear_recurrence_eq_lem_500 ⊢
  linear_combination (-p * q * (j * a * b + 1)) * k + p * j ^ 2 * a ^ 2 * linear_recurrence_eq_lem_500

theorem sum_eq_lem_20 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) (aut : N.IsArtinGaloisExistsPred448) (cone : IsDiffAbsExistsPred) (D : PolynomialRingsNs280) (b : D.MatrixLinearNs1498) (x h : IsPolynomialRingsEqPred490 D.n ℝ)
    (hP : SubmoduleStruct68 b x h) : ∃ (g : CoreArithmeticNs1920 D.n ℂ) (N : ℕ), N ≤ D.n ∧ (∀ z, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (b.sumDef_266 z) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g) ∧
      ‖D.detDef_26 g x‖ ^ 2 = matrixMatrixDef_4 D x ∧ ∀ (d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ),
      (∀ e : Fin b.m × IsPolynomialRingsEqPred490 D.n ℤ, W * ConvexMeasureNs736 D.L (Fin N) ℤ (b.N e.1) e.2 = 0) → Function.Injective (W.map (Int.castRingHom ℂ)).vecMul →
      (∀ w, (∀ e : Fin b.m × IsPolynomialRingsEqPred490 D.n ℤ, w ᵥ* (ConvexMeasureNs736 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) →
        ∃ t, w = t ᵥ* W.map (Int.castRingHom ℂ)) → d ≠ 0 ∧ W.map (Int.castRingHom ℝ) ∈ convexMeasureDef_726 h (Fin d) (Fin N) ∧
      (∀ m m' (s : ℂ), W.map (Int.castRingHom ℂ) * rho (Fin N) m = s • (W.map (Int.castRingHom ℂ) * rho (Fin N) m') →
        ∀ y, D.detDef_26 (g * m) y = s * D.detDef_26 (g * m') y) ∧
      ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∃ (σ : ℝ) (p k : CoreArithmeticNs1920 D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ CoreArithmeticNs1730 D p ∧
        CoreArithmeticNs1730 D k ∧ k *ᵥ y = x ∧ R.det ^ 2 = 1 ∧
        (W * rho (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * rho (Fin N) p) ∧
        (W * rho (Fin N) γ.1).map (Int.castRingHom ℂ) = (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * rho (Fin N) k).map ofRealHom) ∧
        ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ ^ 2 * CoreArithmeticNs3740.rho D (p *ᵥ y) x = σ ^ 2 * matrixMatrixDef_4 D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : CoreArithmeticNs1322 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_8808 hx.1, neg_mulVec], hP.det_eq_lem_342, hP.IsConvexMeasureLtPred44⟩
  have hX := (coe D x hP.mem.1).1
  have matrix_linear_eq_lem_5150 : ∀ x ∈ matrix_linear_nonempty_lem_12 D.L, ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L x, ∃ Y, matrixDef_210 D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, abelianHeightsDef_526, r1, h_eq_hyp_6922, e0⟩ : ∃ g₀ g₁, CoreArithmeticNs1730 D g₀ ∧ CoreArithmeticNs1730 D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := matrix_linear_eq_lem_5150 x hx _ (hX ▸ ho)
    exact ⟨_, _, det_mem_lem_16 D Y, det_mem_lem_16 D (-Y), by rw [matrix_linear_eq_lem_11984, core_arithmetic_eq_lem_19690], h1.symm⟩
  have artin_galois_ne_zero_lem_828 := mul_eq_one_comm.1 h_eq_hyp_6922
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, artin_galois_ne_zero_lem_828, one_mulVec]
  obtain ⟨η, convexMeasureDef_106, n1, h_step_hyp_62738, matrix_linear_mem_lem_2576⟩ := core_arithmetic_eq_zero_lem_48 aut D t
  have complexAnalyticDef_42 := core_arithmetic_eq_zero_lem_140 D convexMeasureDef_106
  have ee' := mul_eq_one_comm.1 complexAnalyticDef_42
  have hp : MatrixLinearNs2814 D.L (D.e2 η) := ((aut D).1 η convexMeasureDef_106).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ mvpoly_poly_eq_lem_10 x := ⟨_, rfl⟩
  rw [← hT] at matrix_linear_mem_lem_2576
  have convexMeasureDef_830 : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.matrix_linear_eq_lem_11628 complexAnalyticDef_42, ← neg_mul, ← mul_neg, ← matrix_linear_eq_lem_2648 hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := core_arithmetic_eq_lem_6962 I_sq (core_arithmetic_eq_lem_14018 (matrix_linear_eq_lem_2648 D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, diff_det_eq_of_matrix_lem_6⟩ := matrix_det_exists_lem_20 _ hE
  obtain ⟨G, hG⟩ : ∃ G : CoreArithmeticNs1920 D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have h_le_hyp_10430 : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), matrix_eq_lem_2070 artin_galois_ne_zero_lem_828, one_mul, complexAnalyticDef_42]
  have h_eq_hyp_2758 : G * idealSumDef I (ad D.L ℂ T) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * G := by
    rw [hG, matrix_linear_eq_lem_8588 ((core_arithmetic_eq_of_matrix_lem_304 abelianHeightsDef_526.1.2).mul (hp.core_arithmetic_eq_lem_90 complexAnalyticDef_42)), ← mulVec_mulVec, hT, mulVec_mulVec (mvpoly_poly_eq_lem_10 x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ mvpoly_poly_eq_lem_10 x = _ from (matrix_linear_eq_of_matrix_lem_1158 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = idealSumDef I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← h_eq_hyp_2758, ← mul_assoc, h_le_hyp_10430, one_mul]
  have a2 : A * G * idealSumDef I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, h_eq_hyp_2758, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have h_step_hyp_48840 : ∀ m y, D.detDef_26 (G * m) y = (matrix_det_deriv_eq_zero_lem (A * G) ᵥ* rho (Fin N) m ᵥ* rho (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [matrix_eq_lem_2600, matrix_eq_lem_2600, PolynomialRingsNs280.detDef_26, mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem _), diff_det_eq_of_matrix_lem_6]
    simp only [matrix_det_deriv_eq_zero_lem, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (b.N j))) ∧ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (b.N j)) ∈ ConvexMeasureNs1494 D.L h 1 := fun j =>
    ⟨funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248], funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248],
      coeff_iff_lem_68.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← matrix_linear_eq_lem_4996, hu, matrix_linear_eq_zero_lem_1314]
  have hj : ∀ e k : CoreArithmeticNs1920 D.n ℝ, e.map ofRealHom * D.e2 (-η) = D.e2 (-η) * e.map ofRealHom → CoreArithmeticNs1730 D k → k *ᵥ D.y₀ = D.y₀ →
      D.detDef_26 (G * (e * (g₁ * k)).map ofRealHom) D.y₀ = D.detDef_26 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := fun e k c2 rk hk => by
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [PolynomialRingsNs280.co, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero,
        sub_zero, PolynomialRingsNs280.e2, sum_eq_zero_lem_176, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = D.mvpoly_poly_coeff_ne_zero_lem x * (g₁ * k).map ofRealHom := by
      have := matrix_linear_eq_lem_8588 (core_arithmetic_eq_of_matrix_lem_304 (CoreArithmeticNs1730.mul r1 rk).1.2) I (mvpoly_poly_eq_lem_10 D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = _ from (matrix_linear_eq_of_matrix_lem_1158 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    unfold PolynomialRingsNs280.detDef_26
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  refine ⟨G, N, by simpa [hAB] using (rank_mul_le_left A B).trans A.rank_le_width, fun z => ?_, ?_, fun d W h_prod_ne_zero_hyp_6 h_integrable_hyp_114 hWs => ?_⟩
  · have h1 := (core_arithmetic_eq_zero_lem_572 convexMeasureDef_830 (by rw [neg_sq, I_sq]) (hU (b.sumDef_266 z) (by
      rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, matrix_linear_mem_lem_2576 _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← h_eq_hyp_2758, mul_assoc, PolynomialRingsNs280.e2, mul_add (idealSumDef _ _), mul_add (idealSumDef _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (idealSumDef _ _), h1]
    simp
  · have mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D 1 := h_eq_hyp_6922 ▸ CoreArithmeticNs1730.mul abelianHeightsDef_526 r1
    have h1 := hj 1 1 (by simp) mvpoly_poly_tot_deg_exists_lem_18 (one_mulVec _)
    obtain ⟨h2, h3⟩ := CoreArithmeticNs1730.norm_integral_eq_of_measurable_lem cone r1
    have h4 := (CoreArithmeticNs1730.norm_integral_eq_of_measurable_lem cone mvpoly_poly_tot_deg_exists_lem_18).1
    rw [one_mul, mul_one, h_eq_hyp_6922, h3] at h1
    rw [← h1, one_mulVec, matrix_linear_mem_lem_2622 cone, norm_mul, e1] at h4
    rw [e1, matrix_linear_mem_lem_2622 cone] at h2
    linear_combination matrixMatrixDef_4 D x * h4 - ‖D.detDef_26 G x‖ ^ 2 * h2
  have val_fld_4384 : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * ConvexMeasureNs736 D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => core_arithmetic_eq_zero_of_matrix_lem_16 fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (h_prod_ne_zero_hyp_6 (j, Pi.single i 1))
      simp only [Matrix.map_mul, core_arithmetic_eq_lem_13012, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (matrix_det_deriv_eq_zero_lem (A * G)) fun e => by
    have h1 := matrix_linear_mem_lem_2576 _ (hN e.1).2.2
    rw [core_arithmetic_eq_lem_13012, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ e.2 = z
    generalize mvpoly_poly_eq_lem_10 _ = u at h1 ⊢
    have h2 := core_arithmetic_eq_lem_2594 convexMeasureDef_830 (hU u h1) (matrix_linear_eq_lem_1810 convexMeasureDef_830 z) (matrix_linear_eq_lem_11942 convexMeasureDef_830 z)
    rw [← matrix_linear_eq_lem_4996] at h2
    have h3 := matrix_linear_eq_of_matrix_lem_80 (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [ConvexMeasureNs736, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      core_arithmetic_eq_zero_lem_448 hx h1, zero_smul]
  set IsMatrixLinearExistsPred280 := W.map (Int.castRingHom ℂ) with h_cont_hyp_88
  set ArtinGaloisNs2734 := W.map (Int.castRingHom ℝ) with hWr
  have h_step_hyp_41694 : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : CoreArithmeticNs1920 D.n ℂ, MatrixLinearNs2814 D.L p → p * p' = 1 → (∀ u ∈ ConvexMeasureNs1494 D.L h 1, ∃ s : ℂ, p *ᵥ mvpoly_poly_eq_lem_10 u = s • mvpoly_poly_eq_lem_10 u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, IsMatrixLinearExistsPred280 * rho (Fin N) p = R * IsMatrixLinearExistsPred280 := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((IsMatrixLinearExistsPred280 * rho (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : IsMatrixLinearExistsPred280 * rho (Fin N) p * (ConvexMeasureNs736 D.L (Fin N) ℤ (b.N e.1) e.2).map (Int.castRingHom ℂ) = 0) k
      rw [core_arithmetic_eq_lem_13012, Matrix.mul_assoc, core_arithmetic_eq_of_matrix_lem_450 h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, val_fld_4384, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have matrix_linear_eq_lem_1150 : ∀ (p : CoreArithmeticNs1920 D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → IsMatrixLinearExistsPred280 * rho (Fin N) p = R * IsMatrixLinearExistsPred280 → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * IsMatrixLinearExistsPred280 = (1 : Matrix (Fin d) (Fin d) ℂ) * IsMatrixLinearExistsPred280 := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← matrix_eq_lem_1748, h1, abelian_heights_eq_zero_lem_150, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => h_integrable_hyp_114 (congrFun h3 k), det_one]
  have hK : ArtinGaloisNs2734 ∈ convexMeasureDef_726 h (Fin d) (Fin N) := fun u hu z => by
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hP.top u).1 ((coeff_iff_lem_68.1 hu).trans (one_smul _ _)))
    rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, val_fld_4384, smul_zero]
  have matrix_eq_lem_1854 : ∀ v ∈ submoduleDef_176 D.L h, ∃ σ : ℝ, 0 < σ ∧ ArtinGaloisNs2734 * rho (Fin N) (exp (ad D.L ℝ v)) = σ • ArtinGaloisNs2734 := fun v core_arithmetic_eq_lem_15176 =>
    (submodule_abs_mem_lem_30 core_arithmetic_eq_lem_15176).elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => exp_eq_of_matrix_lem_12 (congrFun (h1 _ hK) k)⟩
  have mvpolyPolyDef_950 : ∀ m m' (s : ℂ), IsMatrixLinearExistsPred280 * rho (Fin N) m = s • (IsMatrixLinearExistsPred280 * rho (Fin N) m') → ∀ y, D.detDef_26 (G * m) y = s * D.detDef_26 (G * m') y :=
    fun m m' s e y => by rw [h_step_hyp_48840, h_step_hyp_48840, hτ, vecMul_vecMul τ, vecMul_vecMul τ IsMatrixLinearExistsPred280, e, vecMul_smul, smul_vecMul]; rfl
  obtain ⟨h_eq_hyp_4540, h_step_hyp_41944⟩ := rep _ _ (matrix_linear_eq_lem_8440 convexMeasureDef_830) (matrix_linear_eq_lem_4560 convexMeasureDef_830) fun u hu => ⟨-1, by
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_linear_mem_lem_2576 u hu, mulVec_smul, matrix_linear_mem_lem_2576 u hu]
    linear_combination (norm := module) (2 * I_sq) • mvpoly_poly_eq_lem_10 u⟩
  refine ⟨?_, hK, mvpolyPolyDef_950, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (matrix_eq_lem_2600 (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 h_le_hyp_10430, Matrix.one_mul, hAB] at this
    simp [matrix_det_deriv_eq_zero_lem, vecMul, dotProduct] at this
  obtain ⟨q, coreArithmeticDef_224, hq⟩ : ∃ q, CoreArithmeticNs1730 D q ∧ q *ᵥ D.y₀ = y := (matrix_linear_eq_lem_5150 _ D.mem y hy).elim fun Y h1 => ⟨_, det_mem_lem_16 D Y, h1.2.symm⟩
  have h_eq_hyp_88 : CoreArithmeticNs1730 D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, log_sum_prod_exists_lem, v3, abelian_heights_eq_lem_2914, Y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := t.matrix_exists_lem_156 (matrix_linear_eq_lem_5150 x hx) (hX ▸ h_eq_hyp_88.2 y hy)
  obtain ⟨z, σ, separable_eq_lem_16, hσ, hz, h_eventually_hyp_96⟩ : ∃ z, ∃ σ : ℝ, CoreArithmeticNs1730 D z ∧ 0 < σ ∧ ArtinGaloisNs2734 * rho (Fin N) z = σ • ArtinGaloisNs2734 ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, witt_subspace_eq_lem_2272, core_arithmetic_ne_zero_lem_70, h3⟩ := And.intro (matrix_eq_lem_1854 _ m1) (And.intro (matrix_eq_lem_1854 _ log_sum_prod_exists_lem) (matrix_eq_lem_1854 _ abelian_heights_eq_lem_2914))
    exact ⟨_, s1 * s2 * witt_subspace_eq_lem_2272, CoreArithmeticNs1730.mul (CoreArithmeticNs1730.mul (det_mem_lem_16 D v1) (det_mem_lem_16 D v2)) (det_mem_lem_16 D v3), by positivity, by
      simp only [matrix_eq_lem_1748, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], h_eventually_hyp_96⟩
  have re : CoreArithmeticNs1730 D (exp (ad D.L ℝ Y)) := det_mem_lem_16 D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ mvpoly_poly_eq_lem_10 u = mvpoly_poly_eq_lem_10 u := fun u hu =>
    (matrix_linear_eq_of_matrix_lem_1158 _ _).symm.trans (by rw [sum_eq_lem_1124 (by rw [hu, mulVec_zero]), hu, add_zero])
  have h_step_hyp_26884 := matrix_linear_eq_lem_11270 hx core_arithmetic_le_lem_1694
  have matrixLinearDef_166 := core_arithmetic_eq_lem_19690 (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at h_step_hyp_26884 matrixLinearDef_166
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := core_arithmetic_eq_of_matrix_lem_304 re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [h_step_hyp_62738, mulVec_add, mulVec_smul, fx _ h_val_hyp_172, fx _ IsWittSubspaceLtPred50]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (core_arithmetic_eq_of_matrix_lem_304 re.1.2) (matrix_eq_lem_2070 matrixLinearDef_166) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have h_le_hyp_668 : R.det ^ 2 = 1 := by
    have h1 := matrix_linear_eq_lem_1150 (matrixDef_210 D.L T * e.map ofRealHom) (h_eq_hyp_4540 * R) (by
      have h2 : matrixDef_210 D.L (mvpoly_poly_eq_lem_10 x) = (matrixDef_210 D.L x).map ofRealHom := by
        rw [matrixDef_210, matrixDef_210, matrix_eq_lem_400, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : matrixDef_210 D.L x * e * (matrixDef_210 D.L x * e) = 1 := by
        nth_rw 1 [← h_step_hyp_26884]
        simp only [← mul_assoc, matrix_linear_eq_lem_4560 hx.1, one_mul]
        rw [mul_assoc e', matrix_linear_eq_lem_4560 hx.1, mul_one, mul_eq_one_comm.1 matrixLinearDef_166]
      rw [hT, hp.matrixDef_210 complexAnalyticDef_42, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), matrix_eq_lem_2070 h3, one_mul, complexAnalyticDef_42])
      (by rw [matrix_eq_lem_1748, ← Matrix.mul_assoc, h_step_hyp_41944, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, matrix_linear_eq_lem_1150 _ _ (matrix_linear_eq_lem_4560 convexMeasureDef_830) h_step_hyp_41944, one_mul] at h1
  have h_eq_hyp_4012 := CoreArithmeticNs1730.mul separable_eq_lem_16 re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, CoreArithmeticNs1730 D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, CoreArithmeticNs1730.mul abelianHeightsDef_526 (CoreArithmeticNs1730.mul ((cone D).2.1 _ h_eq_hyp_4012).1 (CoreArithmeticNs1730.mul h_eq_hyp_88 coreArithmeticDef_224)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, h_eventually_hyp_96, mulVec_mulVec x, nonsing_inv_mul _ h_eq_hyp_4012.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, artin_galois_ne_zero_lem_828, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ h_eq_hyp_4012.1.1]⟩
  have IsMvpolyPolyCoeffEventuallyPred := CoreArithmeticNs1730.mul abelianHeightsDef_526 (CoreArithmeticNs1730.mul re (CoreArithmeticNs1730.mul r1 rk))
  have h1 : (W * rho (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (ArtinGaloisNs2734 * rho (Fin N) e * rho (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, mvpoly_poly_eq_lem_1212, ← mul_nonsing_inv_cancel_right q (γ.1.map _) coreArithmeticDef_224.1.1, eγ, mul_assoc, mul_assoc e, matrix_eq_lem_1748,
      matrix_eq_lem_1748, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc ArtinGaloisNs2734]
  have matrix_linear_le_lem_2338 : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  have sumDef_142 := ((cone D).2.1 _ coreArithmeticDef_224).1
  have h_step_hyp_7324 : q⁻¹ *ᵥ y = D.y₀ := by rw [← hq, mulVec_mulVec, nonsing_inv_mul _ coreArithmeticDef_224.1.1, one_mulVec]
  refine ⟨σ, _, _, R, hσ, CoreArithmeticNs1730.mul (CoreArithmeticNs1730.mul r1 IsMvpolyPolyCoeffEventuallyPred) sumDef_142, CoreArithmeticNs1730.mul (CoreArithmeticNs1730.mul r1 rk) sumDef_142, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_7324, hk, e1], h_le_hyp_668, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, artin_galois_ne_zero_lem_828, one_mul, mul_assoc e, matrix_eq_lem_1748 e, Matrix.mul_assoc]
  · rw [← h_step_hyp_41694, h1, matrix_linear_le_lem_2338, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, h_step_hyp_41694, mvpoly_poly_eq_lem_1212 _ e, hR, Matrix.mul_assoc R]
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_hyp_7324, show CoreArithmeticNs3740.rho D _ x = _ from e1 ▸ matrix_linear_eq_lem_7304 cone r1 (IsMvpolyPolyCoeffEventuallyPred.2 _ ho)]
  have h2 : D.detDef_26 (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.detDef_26 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, mvpoly_poly_eq_lem_1212, matrix_linear_le_lem_2338, hWr, h_step_hyp_41694] at h3
    rw [mvpolyPolyDef_950 _ ((e * (g₁ * k)).map ofRealHom) σ (by rw [matrix_eq_lem_1748, ← Matrix.mul_assoc, h3, Matrix.smul_mul]), hj e k c2 rk hk]
  obtain ⟨h3, h4⟩ := CoreArithmeticNs1730.norm_integral_eq_of_measurable_lem cone coreArithmeticDef_224
  have h5 := (CoreArithmeticNs1730.norm_integral_eq_of_measurable_lem cone IsMvpolyPolyCoeffEventuallyPred).1
  have core_arithmetic_eq_lem_23628 := congrArg norm (h4 (G * IsAbsPropPred2 D γ))
  rw [hq] at h3 core_arithmetic_eq_lem_23628
  rw [mul_assoc, show IsAbsPropPred2 D γ = _ from (h_step_hyp_41694 γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, h_step_hyp_41694] at core_arithmetic_eq_lem_23628
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.detDef_26 (G * IsAbsPropPred2 D γ) y‖ * _ at core_arithmetic_eq_lem_23628
  generalize ‖D.detDef_26 (G * IsAbsPropPred2 D γ) y‖ = j at *
  generalize ‖D.detDef_26 (q.map ofRealHom) D.y₀‖ = matrixLinearDef_888 at *
  generalize ‖D.detDef_26 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize matrixMatrixDef_4 D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * matrixMatrixDef_4 D y * h5 - gp * matrixMatrixDef_4 D y * (σ * jp + j * matrixLinearDef_888) * core_arithmetic_eq_lem_23628

end PureShimura.CombinatoricsGraphNs1064.G.I
