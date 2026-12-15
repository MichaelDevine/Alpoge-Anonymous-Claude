import Proofs.MatrixLinear.MatrixLinearNs812DetEq120
import Proofs.PolynomialRings.MatrixLinearNs806MvpolyPolyDeriv
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix Complex MatrixLinearNs642.B PureShimura.AbelianHeightsNs16 Filter Topology Metric
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 MatrixLinearNs1568 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 den matrix_linear_eq_zero_of_mvpoly_poly_lem_124 mvpolyPolyDef_720 artin_galois_exists_of_submodule_lem ConvexMeasureNs1122)
open MatrixLinearNs2372.PolynomialRingsNs244 (matrix_linear_exists_lem_470 matrix_eq_lem_1104 matrix_linear_eq_lem_9064 matrix_linear_eq_lem_11938)
variable {g : ℕ} {κ : Type}

theorem IsMatrixLinearLePred76 [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem IsMvpolyPolyCoeffNeZeroPred {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (matrix_linear_eq_lem_4104 : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 matrix_linear_eq_lem_4104 (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem matrix_linear_eq_of_matrix_lem_4 {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : ConvexMeasureNs1122 x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem mvpoly_poly_ne_zero_lem_320 {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (matrixLinearDef_936 : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ matrixLinearDef_936 ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) matrixLinearDef_936
theorem diff_eq_lem_12 {D : PolynomialRingsNs280} {y f} (a : D.ArtinGaloisNs2220 y) (h : D.ComplexAnalyticNs154 f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem IsNormLePred22 {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem prod_eq_lem_2 (t0 : MatrixLinearNs2372.IsSumLePred106) (u : ℕ → AbelianHeightsNs14 g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : MatrixLinearNs1568 g M → MatrixLinearNs1568 g M) (ζ : MatrixLinearNs1568 g M → ℂ), ∀ σ x x',
    MatrixLinearNs2372.IsMatrixLinearExistsPred124 σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x c) = k * (ζ c * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x' (ρ c)) := by
  have red : ∀ w : artinGaloisDef_1040 g → ℤ, ∃ (c : MatrixLinearNs1568 g M) (ζ : ℂ), ∀ τ : ArtinGaloisNs1088 g, (mvpolyPolyDef_720 τ fun i => (w i : ℚ) / M) = ζ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : MatrixLinearNs1568 g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, IsNormLePred22⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← MatrixLinearNs2372.PolynomialRingsNs244.core_arithmetic_eq_lem_13900 t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (IsNormLePred22 i j).mul_right _
theorem has_deriv_prop_of_diff_deriv_lem {M c 𝒯} (B : MatrixLinearNs2372.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ absDef_314 g) {s : ℂ}
    (h : ∀ i, deriv (fun r => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (of (x r)) i) 0 = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have IsMatrixSumEqPred2 : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have convexMeasureDef_642 : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, CoreArithmeticNs192.MatrixLinearNs1270.IsMatrixSumEqPred2 (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [CoreArithmeticNs192.MatrixLinearNs1270.IsMatrixSumEqPred2, of_apply, Pi.add_apply, Pi.smul_apply, this, IsMatrixSumEqPred2 i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ absDef_314 g :=
    (l.continuousAt.eventually (CoreArithmeticNs192.MatrixLinearNs1270.mvpoly_poly_eq_lem_102 (by rw [e, ← convexMeasureDef_642]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.core_arithmetic_eq_lem_19028 _ m0 (of Δ) s (Matrix.ext IsMatrixSumEqPred2) fun i =>
    have f := (B.artin_galois_prop_lem_1672 i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev convexMeasureDef_642).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem polynomial_rings_prop_lem_1110 (polynomial_rings_prop_lem_952 : MatrixLinearNs2372.IsMatrixLinearExistsPred50) (a2 : MatrixLinearNs2372.MatrixLinearNs2) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (lc : MatrixLinearNs2372.IsCompactNormExistsPred) (t0 : MatrixLinearNs2372.IsSumLePred106) (c0 : MatrixLinearNs2372.CoreArithmeticNs100) (artin_galois_eq_lem_1364 : MatrixLinearNs2372.IsMatrixLinearExistsPred92) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820)
    (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (fr : IsMatrixLinearExistsPred404) (lv : F.CanonicalHeights) : IsMatrixExistsPred190 := fun g D _ π s T is M m0 abelian_heights_eq_lem_2914 => by
  classical
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  have l1 := MatrixLinearNs2372.matrix_linear_eq_lem_7998
  have sqrtNormIntegralDef := MatrixLinearNs2372.abelian_heights_eq_lem_1568
  replace is := core_arithmetic_iff_lem_830.1 is
  obtain ⟨N, 𝒯, core_arithmetic_mem_lem_184, idealNormIdealDiscrDef_2⟩ : ∃ N 𝒯, M ∣ N ∧ MatrixLinearNs2372.ConvexMeasureCellNs8 g N 𝒯 :=
    let ⟨M₀, a, q⟩ := polynomial_rings_prop_lem_952 g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 idealNormIdealDiscrDef_2
  obtain ⟨e, e0, -, witt_subspace_eq_lem_2272⟩ := st g N 𝒯 idealNormIdealDiscrDef_2
  replace lc := lc g N 𝒯 idealNormIdealDiscrDef_2
  obtain ⟨MatrixLinearNs996, -, _, c', _, -, -, -, -, -, B⟩ := idealNormIdealDiscrDef_2
  obtain ⟨t, ht⟩ : ∃ t : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g, ∀ τ ∈ absDef_314 g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : IsPolynomialRingsEqPred490 D.n ℝ → Prop}, (∀ τ ∈ absDef_314 g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr polynomial_rings_iff_lem_218
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : IsMultiplicativeSpectrumPoint g →* matrixLinearDef_768 D.n, (∀ β, IsMatrixLinearEqPred634 D.L D.y₀ (Φ β)) ∧ ∀ β, CombinatoricsGraphNs618 b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.polynomial_rings_exists_lem_458 sqrtNormIntegralDef
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (matrix_linear_eq_lem_11938 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (artin_galois_exists_of_submodule_lem g N).map Φ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, matrix_zmod_iff_lem_2.2 (((f2 β).zmodZmodDef M).matrix_linear_eq_of_mvpoly_poly_lem_8 (w' := matrix_linear_exists_lem_470 M β⁻¹.1) (h.inj_zmod_exists_lem m0)
      (by rw [← map_mul, matrix_linear_eq_lem_11938, map_one]) fun x => ?_)⟩
    rcases B.polynomial_rings_prop_of_mvpoly_poly_lem_702 β u with a | a <;> rw [matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 (core_arithmetic_mem_lem_184.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) i) ∈ AbelianHeightsNs16.finrankDef_12 D := fun i => h.finrankDef_12 ht fr polynomial_rings_iff_lem_218 (f := fun τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ i) (B.artin_galois_prop_lem_1672 i)
    (CoreArithmeticNs192.MatrixLinearNs672.norm_eq_lem_430 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ absDef_314 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(artin_galois_exists_of_submodule_lem g N).map Φ, p * e, Fin (r + 1) → MatrixLinearNs1568 g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, abelian_heights_eq_lem_2914, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (card_prod_ne_zero_lem_2 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (artin_galois_exists_of_submodule_lem g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.core_arithmetic_exists_lem_338 sqrtNormIntegralDef l1 (polynomial_rings_eq_lem_90 lv u)
    exact ⟨β, Units.ext ((f2 β).matrix_linear_eq_of_mvpoly_poly_lem_8 h.inj (matrix_linear_eq_lem_11938 _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := IsMatrixLinearLePred76 (n0 τ m)
    have w := (witt_subspace_eq_lem_2272 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.arithmeticAction sqrtNormIntegralDef (f2 β) m, ht τ m, ht _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := IsMatrixLinearLePred76 (n0 τ m)
    have a' : ∀ i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ' i * (H (π τ') ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ' c ^ r) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ i * (z * (H (π τ) ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, IsNormLePred22, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have matrixLinearDef_936 := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (matrix_linear_eq_of_matrix_lem_4 matrixLinearDef_936 (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 matrixLinearDef_936))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticAction sqrtNormIntegralDef (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := IsMatrixLinearLePred76 (n0 _ o.2)
    exact im y a (has_deriv_prop_of_diff_deriv_lem B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      diff_eq_lem_12 a (h.artinGaloisDef_934 ht fr polynomial_rings_iff_lem_218 i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (mvpoly_poly_ne_zero_lem_320 (f := fun r => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t (y r))) (fun x => H (y x) ^ (p * e) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t (y x)) c ^ r) (fun i => diff_eq_lem_12 a (nm i).1)
        (((diff_eq_lem_12 a h1.1).pow _).mul ((diff_eq_lem_12 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [IsNormLePred22] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → MatrixLinearNs1568 g N => H y ^ (p * e) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412]
    obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.lin_indep_inj_eq_lem_2)
    have pc : ContinuousOn π (absDef_314 g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (artinGaloisDef_132 x)
        rw [h.artinGaloisDef_132 x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (linear_recurrence_eq_lem_486 v), linear_recurrence_eq_lem_500.image_of_continuousOn (pc.mono linear_recurrence_eq_lem_486), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := linear_recurrence_eq_lem_320 S u x v (IsMvpolyPolyCoeffNeZeroPred r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := IsMatrixLinearLePred76 (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → MatrixLinearNs1568 g N => H (π x) ^ (p * e) * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (MatrixLinearNs2372.polynomial_rings_prop_of_mvpoly_poly_lem_412 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticAction sqrtNormIntegralDef (f2 β) (linear_recurrence_eq_lem_486 v')⟩
  · obtain ⟨matrix_linear_eq_lem_12938, τ, _, w, ⟨τ₁, v, β, m, -, primeSpectrumIdealPrimeSpectrumDef_10⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := prod_eq_lem_2 t0 v MatrixLinearNs996
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', core_arithmetic_iff_lem_206⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, artin_galois_iff_lem_86⟩ := artin_galois_eq_lem_1364 g _ _ _ _ m' _ o _ (MatrixLinearNs2372.PolynomialRingsNs244.polynomial_rings_mem_lem_578 sqrtNormIntegralDef β⁻¹ z')
    replace artin_galois_iff_lem_86 := ((core_arithmetic_iff_lem_206 _ o).2.2 _ _).2 artin_galois_iff_lem_86
    obtain ⟨k, linear_recurrence_eq_lem_476, a1⟩ := a1 σ _ _ artin_galois_iff_lem_86
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((sqrtNormIntegralDef g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := artin_galois_iff_lem_86
    have e₁ : MatrixLinearNs2500 σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (MatrixLinearNs2372.PolynomialRingsNs244.matrix_linear_eq_lem_4446 sqrtNormIntegralDef β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.matrix_mem_lem_164 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 h.toArtinGaloisFramesNs
    have linear_recurrence_eq_lem_486 : ∀ K, K ∣ M → card_iff_lem_18 K (u₁ K) = card_iff_lem_18 K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans core_arithmetic_mem_lem_184).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.tensor_liouville_prop_lem_2 sqrtNormIntegralDef c0 artin_galois_eq_lem_1364 K0
      refine (a₁ K K0).matrix_linear_eq_of_mvpoly_poly_lem_8 (h.inj_zmod_exists_lem K0) i ?_
      rw [map_mul, matrix_eq_lem_1104.1 (m₁.core_arithmetic_ne_zero_lem_468 K _ o d'), matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 d' c₁), ← matrix_eq_lem_1104.1 (m.core_arithmetic_ne_zero_lem_468 K _ o d'), ← map_mul, ← primeSpectrumIdealPrimeSpectrumDef_10 K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨matrix_zmod_iff_lem_2.2 ((linear_recurrence_eq_lem_486 3 abelian_heights_eq_lem_2914).trans (matrix_zmod_iff_lem_2.1 matrix_linear_eq_lem_12938)), _, _, _, e₁, rfl, rfl, a₁⟩, matrix_zmod_iff_lem_2.2 (linear_recurrence_eq_lem_486 M dvd_rfl)⟩,
      matrix_linear_eq_of_matrix_lem_4 (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero linear_recurrence_eq_lem_476 z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end PureShimura.MatrixLinearNs806.MatrixLinearNs812
