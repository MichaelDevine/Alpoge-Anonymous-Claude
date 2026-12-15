import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268
import Proofs.PolynomialRings.MatrixLinearNs812MatrixLinearLe
import Proofs.PolynomialRings.PolynomialRingsNs860PolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs812
open Matrix Complex MatrixLinearNs642.B PureShimura.AbelianHeightsNs16 Filter Topology Metric
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 MatrixLinearNs1568 IsMultiplicativeSpectrumPoint PolynomialRingsNs660 absDef_314 artinGaloisDef_132 den matrix_linear_eq_zero_of_mvpoly_poly_lem_124 mvpolyPolyDef_720 artin_galois_exists_of_submodule_lem ConvexMeasureNs1122)
open MatrixLinearNs2372.PolynomialRingsNs244 (matrix_linear_exists_lem_470 matrix_eq_lem_1104 matrix_linear_eq_lem_9064 matrix_linear_eq_lem_11938)
theorem prod_exists_lem_32 (a2 : MatrixLinearNs2372.MatrixLinearNs2) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (lc : MatrixLinearNs2372.IsCompactNormExistsPred) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) (fr : IsMatrixLinearExistsPred404) (lv : F.CanonicalHeights) {g N D ρ π 𝒯}
    (s : IsInjSumIffPred D ρ π) (abelian_heights_eq_lem_2914 : 3 ∣ N) (idealNormIdealDiscrDef_2 : MatrixLinearNs2372.ConvexMeasureCellNs8 g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → ArtinGaloisNs1088 g), (∀ τ ∈ absDef_314 g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ MvpolyPolyDerivStruct34 D N Λ k fun y (I : Fin r → MatrixLinearNs1568 g N) => H y * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := matrix_linear_exists_lem_520 s
  have l1 := MatrixLinearNs2372.matrix_linear_eq_lem_7998
  have sqrtNormIntegralDef := MatrixLinearNs2372.abelian_heights_eq_lem_1568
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
  have le : (artin_galois_exists_of_submodule_lem g N).map Φ ≤ D.core_arithmetic_eq_of_matrix_lem_476 N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, matrix_zmod_iff_lem_2.2 (((f2 β).zmodZmodDef N).matrix_linear_eq_of_mvpoly_poly_lem_8 (w' := matrix_linear_exists_lem_470 N β⁻¹.1) (h.inj_zmod_exists_lem MatrixLinearNs996)
      (by rw [← map_mul, matrix_linear_eq_lem_11938, map_one]) fun x => ?_)⟩
    rcases B.polynomial_rings_prop_of_mvpoly_poly_lem_702 β u with a | a <;> rw [matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N (t y) i) ∈ AbelianHeightsNs16.finrankDef_12 D := fun i => h.finrankDef_12 ht fr polynomial_rings_iff_lem_218 (f := fun τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 N τ i) (B.artin_galois_prop_lem_1672 i)
    (CoreArithmeticNs192.MatrixLinearNs672.norm_eq_lem_430 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ absDef_314 g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(artin_galois_exists_of_submodule_lem g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, MatrixLinearNs996, abelian_heights_eq_lem_2914, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (card_prod_ne_zero_lem_2 fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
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
end PureShimura.MatrixLinearNs806.MatrixLinearNs812
namespace MixedShimura.MatrixLinearNs228
open PureShimura MvPolynomial Finset
theorem polynomial_rings_eq_of_mvpoly_poly_lem_560 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem matrix_linear_eq_lem_2 {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem polynomial_rings_prop_lem_1496 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (wp : MatrixLinearNs806.IsProdExistsPred6) (wz : MatrixLinearNs806.ArtinGaloisStruct120) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) :
    IsAbsMemPred24 := fun g => (a.b.val_fld_284 g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 abelian_heights_eq_lem_2914 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := MatrixLinearNs806.MatrixLinearNs812.prod_exists_lem_32 a.G.f.val_fld_3636 st a.G.f.val_fld_5364 core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_iff_lem_218 x.matrix_linear_prop_lem_1014 x.lv B.sum_prod_eq_lem_184 abelian_heights_eq_lem_2914 G.polynomial_rings_prop_lem_952
  obtain ⟨k', w'⟩ := MatrixLinearNs806.PolynomialRingsNs860.polynomial_rings_exists_lem_494 x.loc b m0 abelian_heights_eq_lem_2914
  obtain ⟨_, w⟩ := wp _ _ _ _ B.card_prod_le_lem_40 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 abelian_heights_eq_lem_2914).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (OptimalSubvarieties.tau_2 q.1) ∈ B.CoreArithmeticNs3580.X := fun q u => B.sum_prod_eq_lem_184.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.IsMatrixLinearLePred q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.card_prod_le_lem_40.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, matrixLinearDef_936, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [OptimalSubvarieties.IsDegMemPred, OptimalSubvarieties.suppCoeffDef])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have linear_recurrence_eq_lem_486 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 q.1) c * γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have linear_recurrence_eq_lem_500 : ∀ q ∈ B.X r, (H (B.π (OptimalSubvarieties.tau_2 q.1)) ^ k') ^ d * eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (MatrixLinearNs806.artin_galois_exists_lem_240 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.IsMatrixLinearLePred q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← polynomial_rings_eq_of_mvpoly_poly_lem_560 hP, ← polynomial_rings_eq_of_mvpoly_poly_lem_560 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [CoreArithmeticNs3622.artin_galois_exists_lem_240, MatrixLinearNs806.artin_galois_exists_lem_240, CoreArithmeticNs3622.IsMatrixLinearLePred, MatrixLinearNs806.card_abs_prod_le_lem, prod_mul_distrib, linear_recurrence_eq_lem_486 q u, show (t fun i => B.π (OptimalSubvarieties.tau_2 q.1) i) = OptimalSubvarieties.tau_2 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at linear_recurrence_eq_lem_500
  have q0 : eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ p) Q = 0 := v (fun q => eval (CoreArithmeticNs3622.artin_galois_exists_lem_240 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (matrix_linear_eq_lem_2 fun _ => matrix_linear_eq_lem_2 fun _ =>
    matrix_linear_eq_lem_2 fun _ => isHomogeneous_X _ _).mul (matrix_linear_eq_lem_2 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((linear_recurrence_eq_lem_500 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((linear_recurrence_eq_lem_500 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (matrixLinearDef_936 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem schemes_curves_prop_of_mvpoly_poly_lem_68 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (core_arithmetic_eq_lem_9840 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs820) (polynomial_rings_eq_of_matrix_lem_166 : MatrixLinearNs2372.MatrixLinearNs1428.IsComplexAnalyticEqPred322) (polynomial_rings_iff_lem_218 : MatrixLinearNs642.MvpolyPolyCoeffStruct60) : IsAbsMemPred24 :=
  polynomial_rings_prop_lem_1496 a x y.wp y.wz st core_arithmetic_eq_lem_9840 polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_iff_lem_218
end MixedShimura.MatrixLinearNs228
