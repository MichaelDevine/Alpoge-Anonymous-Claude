import Proofs.MatrixLinear.IMatrixLinearMem
import Proofs.CombinatoricsGraph.IDerivEq116
import Proofs.MatrixLinear.HMatrixEq1370
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G.I
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U Filter Topology
open W (CoreArithmeticNs4008 norm_integral_eq_of_measurable_lem IsPolynomialRingsNeZeroPred)
open NormedSpace (exp)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 wittSubspaceDef_836)
open scoped N.CoreArithmeticNs3758
open Complex hiding exp
open P (mvpoly_poly_coeff_le_lem_62)
open H (combinatoricsGraphDef_36 combinatorics_graph_le_lem_2564 combinatorics_graph_le_lem_676)
variable {D : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n}
theorem matrix_mem_lem_62 (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) {M : ℕ} (d : 3 ∣ M) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : γ.1.map (Int.castRingHom ℝ) ∈ CoreArithmeticNs4008 D := by
  choose A hA using fun i j => (Int.natCast_dvd_natCast.2 d).trans ((((card_abs_eq_lem_4 D M).1 γ).1 h).2 i j)
  convert sum_eq_lem_2258 D (matrixMatrixDef_106 γ) 1 s ((card_abs_eq_lem_4 D M).2 γ (combinatorics_graph_le_lem_676 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [matrixMatrixDef_106, Matrix.one_apply, this]) using 1
  exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
theorem core_arithmetic_eq_lem_20320 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (h : T ≤ l * ‖j‖ ^ 2) (m : ℕ) : ‖1 / j ^ (2 * m)‖ * (l * ‖j‖ ^ 2) ^ m = l ^ m := by
  have : ‖j‖ ≠ 0 := fun z => by rw [z] at h; linarith
  rw [norm_div, norm_one, norm_pow, pow_mul, mul_pow]
  field_simp
theorem mvpoly_poly_eq_lem_4 {j : ℂ} {l T : ℝ} (t : 2 ≤ T) (q : T ≤ l * ‖j‖ ^ 2) {e ν m : ℕ} (k : e * (ν + 1) ≤ m) :
    ‖1 / j ^ (2 * m)‖ * ((l * ‖j‖ ^ 2) ^ e) ^ ν * (l * ‖j‖ ^ 2) ^ e ≤ l ^ m := by
  rw [← core_arithmetic_eq_lem_20320 t q m, mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) k) (norm_nonneg _)
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {ι p : Type} {f : ι → p → ℤ} {j : ι → ℂ} {i₁ : ι} {T Λ : ℝ} {e ν m a ζ M : ℕ} (IsSchemesCurvesNeZeroPred10 : ∀ (β : ι → ℝ) (F : ι → ℂ) (K : ℝ), 0 ≤ K →
    (∀ i, 1 ≤ β i ∧ (∀ q, |(f i q : ℝ)| ≤ β i) ∧ ‖F i‖ * β i ^ ν ≤ K) → ‖∑' i, F i‖ ≤ K * 2 ^ ζ) (t : 2 ≤ T)
    (s : Summable fun i => 1 / j i ^ (2 * m)) (h : ∀ i, T ≤ Λ * ‖j i‖ ^ 2 ∧ ∀ q, |(f i q : ℝ)| ≤ (Λ * ‖j i‖ ^ 2) ^ e ∧
      (M : ℤ) ∣ f i q - f i₁ q) (artin_galois_mem_lem_526 : Function.Injective f) (linear_recurrence_eq_lem_500 : Λ * ‖j i₁‖ ^ 2 = T ^ a) (k : e * (ν + 1) ≤ m)
    (CoreArithmeticNs2580 : T ^ (a * m + ζ + 1 + 1) ≤ M) : ‖1 / j i₁ ^ (2 * m)‖ ≤ 2 * ‖∑' i, 1 / j i ^ (2 * m)‖ := by
  have linear_recurrence_eq_lem_320 := core_arithmetic_eq_lem_20320 t (h i₁).1 m
  have linear_recurrence_eq_lem_844 := fun q => ((h i₁).2 q).1
  rw [linear_recurrence_eq_lem_500, ← pow_mul] at linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
  have linear_recurrence_eq_lem_372 := artin_galois_le_lem_212 t (le_refl (T ^ (a * m))) (pow_le_pow_left₀ zero_le_two t ζ) (by positivity)
  replace linear_recurrence_eq_lem_372 := (core_arithmetic_eq_lem_14088 t (core_arithmetic_eq_lem_14088 t linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_372) (core_arithmetic_eq_lem_14088 t linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_372)).trans CoreArithmeticNs2580
  have core_arithmetic_le_of_matrix_zmod_lem := (computable_le_lem_16 t (Nat.mul_le_mul_left a ((Nat.le_mul_of_pos_right e ν.succ_pos).trans k))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := ζ) one_le_two))
  classical
  have core_arithmetic_eq_lem_21820 := IsSchemesCurvesNeZeroPred10 _ (fun i => if i = i₁ then 0 else 1 / j i ^ (2 * m)) (‖1 / j i₁ ^ (2 * m)‖ / 2 / 2 ^ ζ) (by positivity) fun i =>
    ⟨one_le_pow₀ (by linarith [(h i).1]), fun q => ((h i).2 q).1, by
      split_ifs with q
      · rw [norm_zero, zero_mul]
        positivity
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (artin_galois_mem_lem_526.ne q)
      have witt_subspace_eq_lem_336 := Int.cast_mono (R := ℝ) (Int.le_abs_of_dvd (sub_ne_zero.2 hp) ((h i).2 p).2)
      rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at witt_subspace_eq_lem_336
      replace witt_subspace_eq_lem_336 := witt_subspace_eq_lem_336.trans ((abs_sub _ _).trans (add_le_add ((h i).2 p).1 ((linear_recurrence_eq_lem_844 p).trans core_arithmetic_le_of_matrix_zmod_lem)))
      rw [div_div, le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right (((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _)
        (pow_nonneg ((abs_nonneg _).trans ((h i).2 p).1) _)))).trans ((mvpoly_poly_eq_lem_4 t (h i).1 k).trans linear_recurrence_eq_lem_320.ge)) (by positivity)
      linarith [show 0 ≤ T ^ (a * m) * 2 ^ ζ by positivity]⟩
  have core_arithmetic_eq_lem_17608 := norm_le_add_norm_add (1 / j i₁ ^ (2 * m)) (∑' i, if i = i₁ then 0 else 1 / j i ^ (2 * m))
  rw [← s.tsum_eq_add_tsum_ite i₁] at core_arithmetic_eq_lem_17608
  rw [div_mul_cancel₀ _ (by positivity)] at core_arithmetic_eq_lem_21820
  linarith
theorem card_le_of_mvpoly_poly_lem_20 {p q : Type} [Fintype p] [Fintype q] (Z : matrixLinearDef_768 D.n → Matrix p q ℤ) {ν e r : ℕ} (l : Fintype.card (p × q) ≤ ν) {g : CoreArithmeticNs1920 D.n ℂ}
    (matrix_linear_eq_lem_534 : ∀ γ γ', Z γ = Z γ' → D.detDef_26 (g * IsAbsPropPred2 D γ) = D.detDef_26 (g * IsAbsPropPred2 D γ')) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ u ∈ D.X, ∃ Λ ≤ A * (1 + ‖u‖) ^ r,
      ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → 1 ≤ Λ * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) u‖ ^ 2 ∧ ArtinGaloisNs2372 ((Z γ).map (Int.castRingHom ℝ)) ((Λ * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) u‖ ^ 2) ^ e)) :
    B.MatrixLinearNs2450 g (3 ^ ν * A ^ (e * ν + 1)) ((r + 2) * (e * ν + 1)) := fun u mu => by
  obtain ⟨Λ, linear_recurrence_eq_lem_486, h⟩ := h u mu
  have s1 : 1 ≤ 1 + ‖u‖ := le_add_of_nonneg_right (norm_nonneg _)
  generalize 1 + ‖u‖ = s at linear_recurrence_eq_lem_486 s1 ⊢
  have linear_recurrence_eq_lem_476 := one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ (n := r) s1)
  have linear_recurrence_eq_lem_500 : ∀ v : ℝ, 1 ≤ v → 3 ^ ν * (A * s ^ r * v ^ 2) ^ (e * ν + 1) ≤ 3 ^ ν * A ^ (e * ν + 1) * (s * v) ^ ((r + 2) * (e * ν + 1)) :=
    fun v v1 => by
      rw [pow_mul _ (r + 2), mul_assoc (3 ^ ν), ← mul_pow, mul_pow s, mul_assoc]
      gcongr <;> omega
  refine ⟨fun γ ia => ?_, fun v v1 S hs => ?_⟩
  · have linear_recurrence_eq_lem_844 := linear_recurrence_eq_lem_500 1 le_rfl
    rw [one_pow, mul_one, mul_one] at linear_recurrence_eq_lem_844
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 ((h γ ia).1.trans ?_)) (mul_le_mul_of_nonneg_right (((le_self_pow₀ linear_recurrence_eq_lem_476
      (Nat.succ_ne_zero _)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))).trans linear_recurrence_eq_lem_844) (norm_nonneg _))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (linear_recurrence_eq_lem_486.trans (le_self_pow₀ linear_recurrence_eq_lem_476 two_ne_zero)) (sq_nonneg _)
  have linear_recurrence_eq_lem_320 := one_le_mul_of_one_le_of_one_le linear_recurrence_eq_lem_476 (one_le_pow₀ (n := 2) v1)
  choose! γ hγ using hs
  refine (card_le_of_matrix_lem_2 S (fun φ => Z (γ φ)) (fun φ a φ' a' q => (hγ φ a).2.1.trans ((congrArg (fun (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : D.X) => F x.1)
    (matrix_linear_eq_lem_534 _ _ q)).trans (hγ φ' a').2.1.symm)) (one_le_pow₀ (n := e) linear_recurrence_eq_lem_320) fun φ a i j => ((h _ (hγ φ a).1).2 i j).trans (pow_le_pow_left₀
      (zero_le_one.trans (h _ (hγ φ a).1).1) (mul_le_mul linear_recurrence_eq_lem_486 (pow_le_pow_left₀ (norm_nonneg _) (hγ φ a).2.2 2) (sq_nonneg _)
        (zero_le_one.trans linear_recurrence_eq_lem_476)) _)).trans (le_trans ?_ (linear_recurrence_eq_lem_500 v v1))
  rw [mul_comm (Fintype.card q), ← Fintype.card_prod, mul_pow, ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) l) (pow_le_pow_right₀ linear_recurrence_eq_lem_320 ((Nat.mul_le_mul_left _ l).trans (Nat.le_succ _)))
    (by positivity) (by positivity)
theorem convex_measure_eq_lem_4730 {b : D.MatrixLinearNs1498} {x y k Y : IsPolynomialRingsEqPred490 D.n ℝ} {g : CoreArithmeticNs1920 D.n ℂ} (mvpoly_poly_eq_lem_1986 : SubmoduleStruct68 b x k) (zmodDef_270 : ad D.L ℝ k *ᵥ Y = Y) (t1 : D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x y)
    (t2 : ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (σ • Y)) x y) (g1 : ∀ z, D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 (b.sumDef_266 z) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g)
    (g2 : ‖D.detDef_26 g x‖ ^ 2 = matrixMatrixDef_4 D x) : ‖D.detDef_26 g y‖ ^ 2 ≤ matrixMatrixDef_4 D y * CoreArithmeticNs3740.rho D y x := by
  obtain ⟨c, rfl⟩ : ∃ c, H.IsArtinGaloisLtPred22 b c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((mvpoly_poly_eq_lem_1986.top Y).1 zmodDef_270)
  replace t1 : N.IsTensorLiouvilleMemPred2 D (H.G b c I) x y := by rw [H.G, H.matrix_linear_eq_zero_lem_604]; exact t1
  have hx := mvpoly_poly_eq_lem_1986.mem.1
  have linear_recurrence_eq_lem_486 := pow_le_pow_left₀ (norm_nonneg _) (H.mvpoly_poly_tot_deg_exists_lem_12 hx (fun ζ z => H.combinatorics_graph_exists_lem_10 hx (by
    rw [H.G, H.matrix_linear_eq_zero_lem_604, show (I * ζ.im) • mvpoly_poly_eq_lem_10 (H.IsArtinGaloisLtPred22 b c) = I • mvpoly_poly_eq_lem_10 (ζ.im • H.IsArtinGaloisLtPred22 b c) from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_assoc]]
    exact t2 _ z)) zero_le_one (show 1 ≤ 2 * I.im by simp)) 2
  have linear_recurrence_eq_lem_500 := H.card_prod_mem_lem_62 hx t1 g
  rw [show D.detDef_26 (g * _) x = D.detDef_26 g x by rw [PolynomialRingsNs280.detDef_26, ← mul_assoc, H.G, g1, PolynomialRingsNs280.detDef_26]] at linear_recurrence_eq_lem_500
  rw [linear_recurrence_eq_lem_500, norm_mul, mul_pow] at g2
  rw [ofReal_one, mul_one] at linear_recurrence_eq_lem_486
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos (norm_pos_iff.2 (H.artin_galois_ne_zero_lem_398 hx t1)) 2) (pow_pos (norm_pos_iff.2 (H.combinatorics_graph_ne_zero_lem_42 hx t1)) 2))
  rw [← mul_assoc, g2, mul_mul_mul_comm, H.matrix_linear_eq_lem_12938 hx t1, H.artin_galois_eq_lem_2758 hx t1, mul_left_comm, ← sq]
  exact mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (combinatorics_graph_le_lem_2564 hx).le

theorem norm_exists_lem_70 (sum_eq_lem_2258 : MatrixLinearNs1676.IsCoprimeMemPred4) (nu : CoreArithmeticNs938) (mvpolyPolyDef_976 : CardStruct10) (galois_mem_lem : IsSubmoduleLogSumExistsPred) (matrix_linear_le_lem_2338 : IsCompactCardNormExistsPred) (n : ℕ) : ∃ c k : ℕ, 0 < k ∧ ∀ D : PolynomialRingsNs280, D.n ≤ n → IsPolynomialRingsNeZeroPred D →
    ∃ Φ : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℝ, ∀ T M y x h, MatrixLinearNs1282 D T 1 y x h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.ArtinGaloisNs1316 M k E ∧
      1 ≤ 2 * (norm_integral_eq_of_measurable_lem D k E y * √(CoreArithmeticNs3740.rho D y x ^ k)) ∧ ∀ u ∈ D.X, ‖E u‖ ≤ Φ T u := by
  obtain ⟨c₁, -, galois_mem_lem⟩ := galois_mem_lem n
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (n + 1) ^ n := ⟨_, rfl⟩
  obtain ⟨c₂, matrix_linear_eq_lem_2540⟩ := matrix_inj_card_exists_lem mvpolyPolyDef_976 n ν c₁
  obtain ⟨a, e, co⟩ := matrix_linear_prop_of_matrix_lem nu n ν c₂
  obtain ⟨c₀, -, nu⟩ := nu n
  obtain ⟨ζ, IsSchemesCurvesNeZeroPred10⟩ := analyticOrderSumDef
  obtain ⟨c', hc⟩ : ∃ c', c' = (2 * (1 * n * 2 + c₀) + 2) * ((e + 1) * (ν * ν) + 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (e + 1) * (2 * (ν * ν) + (c' + 1)) := ⟨_, rfl⟩
  have m1 : 2 * (ν * ν) + (c' + 1) ≤ m := hm ▸ Nat.le_mul_of_pos_left _ e.succ_pos
  have log_sum_prod_exists_lem : (e + 1) * (2 * (ν * ν) + 1) ≤ m := hm ▸ Nat.mul_le_mul_left _ (by omega)
  refine ⟨(a + 1 * n * 2) * m + ζ * (ν * ν) + 1 + 1, 2 * m, by omega, fun D l sp => ?_⟩
  obtain ⟨C₀, C1, artin_galois_le_lem_2234⟩ := norm_le_lem_826 D
  refine ⟨fun T u => (T ^ a * ((C₀ * (1 + ‖u‖) ^ 2) ^ (1 * n)) ^ 2 / matrixMatrixDef_4 D u) ^ m * 2 ^ (ζ * (ν * ν)), fun T M y x h S LinearRecurrenceNs110 CoreArithmeticNs2580 => ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := log_exists_lem_38 S
  have hx := K.1
  have t := K.2.1
  obtain ⟨s, τ, κ, Y, polynomial_rings_iff_lem_218, zmodDef_270, t1, t2⟩ := H.mvpoly_poly_ne_zero_of_finrank_compact_lem hx S.pt.2.2.1
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (galois_mem_lem D l T 1 y x h s τ κ one_pos S polynomial_rings_iff_lem_218).2.2.1
  obtain ⟨p1, p2⟩ := matrix_linear_eq_of_matrix_lem_4 one_pos S polynomial_rings_iff_lem_218
  obtain ⟨g, N, WittSubspaceWeightNs10, g1, g2, matrix_linear_eventually_of_submodule_lem_4⟩ := sum_eq_lem_20 matrix_linear_eq_lem_10916 submodule_eq_lem_448 H.artinGaloisDef_260 combinatoricsGraphDef_36 D b x _ mvpoly_poly_eq_lem_1986
  have N2 := WittSubspaceWeightNs10.trans l
  have sqrtNormIntegralDef : Fintype.card (Fin N → Fin D.n) ≤ ν := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hν]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right n.succ_pos N2)
  obtain ⟨d, W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ := matrix_linear_eq_lem_2540 D T N _ x P b.N l N2 sqrtNormIntegralDef K polynomial_rings_eq_lem_4406
  obtain ⟨d0, wK, mvpolyPolyDef_950, matrix_linear_eventually_of_submodule_lem_4⟩ := matrix_linear_eventually_of_submodule_lem_4 d W complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112
  have core_arithmetic_le_lem_1308 : Fintype.card (Fin d × (Fin N → Fin D.n)) ≤ ν * ν := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul abelianHeightsDef_260 sqrtNormIntegralDef
  have pt : ∀ u ∈ D.X, ∀ (F : CoreArithmeticNs1920 D.n ℝ) (Q : matrixLinearDef_768 D.n) L ℓ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → (∀ j, 𝐐[D, u] (F *ᵥ Pi.single j 1) (F *ᵥ Pi.single j 1) = 1) →
      ArtinGaloisNs2372 L ℓ → 0 ≤ ℓ → (W * rho (Fin N) γ.1).map (Int.castRingHom ℝ) * (rho (Fin N) F * L) =
        (W * rho (Fin N) γ.1).map (Int.castRingHom ℝ) * rho (Fin N) (artinGaloisDef_1108 ℝ Q) →
      T ≤ T ^ a * ℓ ^ 2 / matrixMatrixDef_4 D u * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) u‖ ^ 2 ∧ ArtinGaloisNs2372 ((W * rho (Fin N) γ.1 * rho (Fin N) Q.1).map (Int.castRingHom ℝ))
        ((T ^ a * ℓ ^ 2 / matrixMatrixDef_4 D u * ‖D.detDef_26 (g * IsAbsPropPred2 D γ) u‖ ^ 2) ^ (e + 1)) := fun u mu F Q L ℓ γ ia hF hL convexMeasureDef_642 eL => by
    obtain ⟨σ, p, k, R, h_step_hyp_7516, IsMvpolyPolyCoeffEventuallyPred, rk, mvpolyPolyDef_862, hR, e1, e2, matrix_linear_eq_lem_9940⟩ := matrix_linear_eventually_of_submodule_lem_4 u mu γ ia
    replace eL := (Matrix.map_mul.trans (congrArg _ (mvpoly_poly_eq_lem_1212 _ Q.1))).trans eL.symm
    have cr : ∀ A : Matrix (Fin d) (Fin N → Fin D.n) ℤ, (A.map (Int.castRingHom ℝ)).map ofRealHom = A.map (Int.castRingHom ℂ) :=
      fun A => Matrix.ext fun _ _ => ofReal_intCast _
    exact co D T x P N d _ l N2 sqrtNormIntegralDef abelianHeightsDef_260 d0 K complexAnalyticDef_38 _ F p k L R ℓ σ _ _ u mu hF hL convexMeasureDef_642 (combinatorics_graph_le_lem_2564 mu) h_step_hyp_7516 IsMvpolyPolyCoeffEventuallyPred rk mvpolyPolyDef_862 hR (matrix_exists_lem_128 (matrix_exists_lem_128 complexAnalyticDef_66 γ) Q)
      (by rw [eL, e1, Matrix.smul_mul, Matrix.mul_assoc _ _ L])
      (by rw [← cr, eL, Matrix.map_mul, cr, e2, Matrix.smul_mul, Matrix.mul_assoc _ _ L, Matrix.mul_assoc R, ← Matrix.map_mul]) matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_534 : ∀ γ γ' Q : matrixLinearDef_768 D.n, W * rho (Fin N) γ.1 * rho (Fin N) Q.1 = W * rho (Fin N) γ'.1 * rho (Fin N) Q.1 →
      D.detDef_26 (g * IsAbsPropPred2 D γ) = D.detDef_26 (g * IsAbsPropPred2 D γ') := fun γ γ' Q e => funext fun u => (mvpolyPolyDef_950 _ _ 1 (by
    have := congrArg (·.map (Int.castRingHom ℂ) * rho (Fin N) (Q⁻¹.1.map (Int.castRingHom ℂ))) e
    simp only [Matrix.map_mul, mvpoly_poly_eq_lem_1212, Matrix.mul_assoc, artin_galois_eq_zero_lem_558, mul_one] at this
    exact this.trans (one_smul _ _).symm) u).trans (one_mul _)
  have mvpolyPolySuppDef_90 := fun u (mu : u ∈ D.X) γ ia => (matrix_exists_lem_154 (T := 0) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 mu)) (by simp)).elim fun F q => q.elim fun F' q =>
    q.elim fun _ q => pt u mu F 1 _ _ γ ia (matrix_linear_le_lem_2192 q.1 q.2.1) (combinatorics_graph_prop_of_matrix_lem_4 (artin_galois_le_lem_2234 u mu).1.2.1 N2 (matrix_linear_exists_lem_1044 (artin_galois_le_lem_2234 u mu).1 q.2.1)) (by positivity)
      (by rw [← matrix_eq_lem_1748, ← mul_assoc, q.1, one_mul])
  have T1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨ι, γ, i₁, h_mem_hyp_2934, h_step_hyp_49720, h_step_hyp_29354, h_eq_hyp_5336⟩ := sumDef_340 combinatoricsGraphDef_36 matrix_linear_le_lem_2338 M (k := 2 * m) (card_le_of_mvpoly_poly_lem_20 _ core_arithmetic_le_lem_1308 (fun _ _ => matrix_linear_eq_lem_534 _ _ 1) (r := 2 * (1 * n * 2 + c₀))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := a) T1) (one_le_pow₀ (n := 1 * n * 2 + c₀) C1)) fun u mu => ⟨_, by
      have linear_recurrence_eq_lem_476 := (nu D l u mu _ mvpoly_poly_coeff_le_lem_62).2.2.1
      rw [CoreArithmeticNs3740.rho, A.norm_mem_lem_10 combinatoricsGraphDef_36 mu, matrix_linear_mem_lem_2622 combinatoricsGraphDef_36, norm_one, one_pow, div_one, mul_one] at linear_recurrence_eq_lem_476
      refine (div_le_iff₀ (combinatorics_graph_le_lem_2564 mu)).2 ((le_mul_of_one_le_right (by positivity) (linear_recurrence_eq_lem_476.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one ((matrix_linear_eq_zero_lem_976 _ _).ge.trans' ((matrix_linear_le_lem_368 mvpoly_poly_coeff_le_lem_62).complex_analytic_le_lem_20 _))) (artin_galois_le_lem_2234 u mu).2 _) (combinatorics_graph_le_lem_2564 mu).le))).trans_eq ?_)
      generalize 1 + ‖u‖ = s
      ring, fun γ ia => (mvpolyPolySuppDef_90 u mu γ ia).imp_left T1.trans⟩) (by omega)
  have artin_galois_mem_lem_526 : ∀ Q : matrixLinearDef_768 D.n, Function.Injective fun i (p : Fin d × (Fin N → Fin D.n)) =>
      (W * rho (Fin N) (γ i).1 * rho (Fin N) Q.1) p.1 p.2 := fun Q i j q => h_step_hyp_49720 i j (matrix_linear_eq_lem_534 _ _ Q (Matrix.ext fun a b => congrFun q (a, b)))
  refine ⟨_, h_step_hyp_29354, ?_, fun u mu => ?_⟩
  swap
  · have q := fun i => mvpolyPolySuppDef_90 u mu _ (combinatorics_graph_le_lem_676 (h_mem_hyp_2934 i))
    have o := fun i => one_le_pow₀ (n := e + 1) (T1.trans (q i).1)
    exact IsSchemesCurvesNeZeroPred10 _ _ _ _ _ _ _ core_arithmetic_le_lem_1308 (artin_galois_mem_lem_526 1) (pow_nonneg (div_nonneg (mul_nonneg (pow_nonneg T.cast_nonneg _) (sq_nonneg _)) (combinatorics_graph_le_lem_2564 mu).le) _)
      fun i => ⟨o i, fun p => (q i).2 p.1 p.2,
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (o i)) _)) (o i)).trans (mvpoly_poly_eq_lem_4 t (q i).1 log_sum_prod_exists_lem)⟩
  clear mvpolyPolySuppDef_90 artin_galois_le_lem_2234 nu co matrix_linear_eq_lem_2540 galois_mem_lem matrix_linear_eventually_of_submodule_lem_4 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h_le_hyp_11112 h_step_hyp_29354
  have mvpolyPolyMvpolyDef_202 := S.pt.2.2.2
  rw [← mvpolyPolyMvpolyDef_202] at t1
  have hy := t1.1
  have gy := combinatorics_graph_le_lem_2564 hy
  obtain ⟨χ, hχ⟩ := submodule_abs_mem_lem_30 (p := Fin d) (κ := Fin N) p1
  have re : CoreArithmeticNs1730 D (exp (ad D.L ℝ h)) := det_mem_lem_16 D h
  have linear_recurrence_eq_lem_486 : ‖D.detDef_26 g y‖ ^ 2 = Real.exp χ ^ 2 * matrixMatrixDef_4 D y := by
    have linear_recurrence_eq_lem_486 := congrArg norm (mvpolyPolyDef_950 ((exp (ad D.L ℝ h)).map ofRealHom) 1 (Real.exp χ) (by
      rw [← mvpoly_poly_eq_lem_1212, abelian_heights_eq_zero_lem_150, Matrix.mul_one, show W.map (Int.castRingHom ℂ) = (W.map (Int.castRingHom ℝ)).map ofRealHom from
        Matrix.ext fun _ _ => (ofReal_intCast _).symm, ← Matrix.map_mul, show _ * rho _ _ = Real.exp χ • W.map (Int.castRingHom ℝ) from
        funext fun k => exp_eq_of_matrix_lem_12 (congrFun (hχ _ wK) k)]
      exact Matrix.ext fun _ _ => ofReal_mul _ _) x)
    have linear_recurrence_eq_lem_500 := A.matrix_norm_eq_lem_10 re hx
    rw [show D.detDef_26 (g * Matrix.map _ ofRealHom) x = _ from A.core_arithmetic_mem_lem_210 re hx g, ← mvpolyPolyMvpolyDef_202, norm_mul, norm_mul, mul_one, norm_real,
      Real.norm_of_nonneg (Real.exp_pos χ).le] at linear_recurrence_eq_lem_486
    rw [← mvpolyPolyMvpolyDef_202] at linear_recurrence_eq_lem_500
    refine mul_right_cancel₀ (combinatorics_graph_le_lem_2564 hx).ne' ?_
    generalize ‖IsCardProdExistsPred12 D _ x‖ = J, ‖D.detDef_26 g y‖ = j, ‖D.detDef_26 g x‖ = i at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 g2
    linear_combination (matrixMatrixDef_4 D y * (j * J + Real.exp χ * i)) * linear_recurrence_eq_lem_486 - j ^ 2 * linear_recurrence_eq_lem_500 + Real.exp χ ^ 2 * matrixMatrixDef_4 D y * g2
  obtain ⟨F, F', δ, f1, f2, linear_recurrence_eq_lem_228⟩ := matrix_exists_lem_154 (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hx)) (matrix_linear_eq_lem_4694 (matrix_linear_mem_lem_2604 hx) ((matrix_linear_iff_lem_1196 (matrix_linear_mem_lem_2604 hx)).1 S.pt.2.2.1))
  have sp := fun i => pt y hy (exp (ad D.L ℝ h) * F) P (diagonal (fun I => if ∑ j, δ (I j) < χ then 0 else Real.exp (-∑ j, δ (I j))) *
    rho (Fin N) (F' * artinGaloisDef_1108 ℝ P)) (Real.exp (-χ) * T ^ (1 * n)) _ (combinatorics_graph_le_lem_676 (h_mem_hyp_2934 i)) (fun j => by
      rw [← mulVec_mulVec, mvpolyPolyMvpolyDef_202, matrix_linear_exists_lem_320 re.1, matrix_linear_le_lem_2192 f1 f2]) (fun I J => by
      rw [diagonal_mul, abs_mul]
      refine mul_le_mul ?_ (combinatorics_graph_prop_of_matrix_lem_4 t N2 (matrix_linear_exists_lem_1044 K f2) I J) (abs_nonneg _) (Real.exp_pos _).le
      split_ifs with q
      exacts [abs_zero.trans_le (Real.exp_pos _).le, (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (neg_le_neg (not_lt.1 q)))])
    (mul_nonneg (Real.exp_pos _).le (pow_nonneg T.cast_nonneg _)) (by
      rw [show rho (Fin N) (artinGaloisDef_1108 ℝ P) = rho (Fin N) F * rho (Fin N) (F' * artinGaloisDef_1108 ℝ P) by rw [← matrix_eq_lem_1748, ← mul_assoc, f1, one_mul],
        show exp (ad D.L ℝ h) * F = F * diagonal fun i => Real.exp (δ i) by
          rw [linear_recurrence_eq_lem_228, ← inv_eq_right_inv f1, Matrix.exp_conj _ _ (.of_mul_eq_one _ f1), Matrix.exp_diagonal, inv_eq_right_inv f1, mul_assoc,
            mul_eq_one_comm.1 f1, mul_one, Pi.exp_def, Real.exp_eq_exp_ℝ],
        matrix_eq_lem_1748 F, show rho (Fin N) (diagonal _) = _ from sum_prod_eq_lem_32 _, Matrix.map_mul, mvpoly_poly_eq_lem_1212]
      simp only [← Matrix.mul_assoc]
      refine congrArg (· * _) (Matrix.ext fun a I => ?_)
      rw [mul_diagonal, mul_diagonal, ← Real.exp_sum]
      split_ifs with q
      · exact (mul_zero _).trans (low f1 linear_recurrence_eq_lem_228 hχ (fun w m μ l z a => matrix_linear_mem_lem_248 (p2 μ l z a) m) wK (matrix_mem_lem_62 sum_eq_lem_2258 sp LinearRecurrenceNs110 (h_mem_hyp_2934 i)) a I q).symm
      · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have linear_recurrence_eq_lem_500 : T ^ a * (Real.exp (-χ) * T ^ (1 * n)) ^ 2 / matrixMatrixDef_4 D y * ‖D.detDef_26 (g * IsAbsPropPred2 D (γ i₁)) y‖ ^ 2 = T ^ (a + 1 * n * 2) := by
    rw [(h_eq_hyp_5336 y hy).1, linear_recurrence_eq_lem_486, Real.exp_neg, pow_add, pow_mul _ _ 2]
    clear * - gy
    field_simp
  have cg : ∀ i, (W * rho (Fin N) (γ i).1 * rho (Fin N) P.1).map (Int.castRingHom (ZMod M)) =
      (W * rho (Fin N) P.1).map (Int.castRingHom (ZMod M)) := fun i => by
    rw [Matrix.map_mul, Matrix.map_mul, mvpoly_poly_eq_lem_1212, show (γ i).1.map (Int.castRingHom (ZMod M)) = Matrix.map 1 (Int.castRingHom (ZMod M)) from
      Matrix.ext fun a b => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((((card_abs_eq_lem_4 D M).1 _).1 (h_mem_hyp_2934 i)).2 a b)).symm, ← mvpoly_poly_eq_lem_1212,
      abelian_heights_eq_zero_lem_150, ← Matrix.map_mul, Matrix.mul_one, ← Matrix.map_mul]
  have core_arithmetic_eq_lem_21820 := matrix_linear_prop_of_mvpoly_poly_lem_2 (IsSchemesCurvesNeZeroPred10 _ _ _ _ · · · core_arithmetic_le_lem_1308 (artin_galois_mem_lem_526 P)) t (h_eq_hyp_5336 y hy).2.of_norm (fun i => ⟨(sp i).1, fun p => ⟨(sp i).2 p.1 p.2,
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun ((cg i₁).trans (cg i).symm) p.1) p.2)⟩⟩) (artin_galois_mem_lem_526 P) linear_recurrence_eq_lem_500 log_sum_prod_exists_lem
      (by exact_mod_cast CoreArithmeticNs2580)
  have abelianHeightsDef_526 : 0 ≤ CoreArithmeticNs3740.rho D y x := div_nonneg (mul_pos gy (combinatorics_graph_le_lem_2564 hx)).le (sq_nonneg _)
  have core_arithmetic_eq_lem_2572 : 0 < ‖D.detDef_26 g y‖ ^ 2 := linear_recurrence_eq_lem_486 ▸ mul_pos (pow_pos (Real.exp_pos χ) 2) gy
  rw [norm_integral_eq_of_measurable_lem, mul_comm 2 m, pow_mul (matrixMatrixDef_4 D y), pow_mul (CoreArithmeticNs3740.rho D y x), Real.sqrt_sq (pow_nonneg gy.le _), Real.sqrt_sq (pow_nonneg abelianHeightsDef_526 _), mul_assoc,
    ← mul_pow, ← mul_assoc, mul_comm m 2]
  refine le_trans ?_ (mul_le_mul core_arithmetic_eq_lem_21820 (pow_le_pow_left₀ core_arithmetic_eq_lem_2572.le (convex_measure_eq_lem_4730 mvpoly_poly_eq_lem_1986 zmodDef_270 t1 t2 g1 g2) m)
    (pow_nonneg core_arithmetic_eq_lem_2572.le _) ((norm_nonneg _).trans core_arithmetic_eq_lem_21820))
  rw [(h_eq_hyp_5336 y hy).1, norm_div, norm_one, norm_pow, pow_mul, one_div_mul_cancel (pow_pos core_arithmetic_eq_lem_2572 m).ne']

end PureShimura.CombinatoricsGraphNs1064.G.I
