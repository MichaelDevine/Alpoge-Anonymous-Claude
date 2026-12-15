import Proofs.PolynomialRings.JMatrixEq1402
import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
import Proofs.MatrixLinear.AbCoreArithmeticExists
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int CoreArithmeticNs146 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54 ComplexAnalyticNs18 CoreArithmeticNs40 norm_integral_eq_of_measurable_lem MatrixLinearReductionNs ConvexMeasureGenNs SchemesCurvesNs450 IsMvpolyPolyIdealMemPred8 WittSubspaceNs386 coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixMatrixExistsPred24)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval IsHomogeneous)
open MatrixLinearNs2372.CurveReduction
variable {D : PolynomialRingsNs280} {M k w j : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {Γ : Subgroup (matrixLinearDef_768 D.n)} {κ : Type}

theorem val_lt_lem_18 : SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [artin_galois_iff_lem_86, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem core_arithmetic_iff_lem_556 : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧ AbelianHeightsNs16.CoreArithmeticNs1810 D Γ k f := by
  simp only [CoreArithmeticStepNs2, CoreArithmeticNs3740.TensorLiouvilleNs16, val_lt_lem_18, mul_one, one_mul, forall_const]; rfl
theorem matrix_linear_lt_lem_86 (h : D.ArtinGaloisNs1316 M k f) : CoreArithmeticStepNs2 D (D.core_arithmetic_eq_of_matrix_lem_476 M ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3) 1 k f := core_arithmetic_iff_lem_556.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem polynomial_rings_prop_lem_952 (lv : F.CanonicalHeights) (p : 0 < M) : ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.core_arithmetic_eq_of_matrix_lem_476 M ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.core_arithmetic_eq_of_matrix_lem_476 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i)).trans (MatrixLinearNs806.matrix_norm_iff_of_prime_lem.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [ConvexMeasureCellNs8, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {D₀ : PolynomialRingsNs280} {ι N X} (h : ContainsSpecialLinear D₀) (b : IsMatrixPrimeNormExistsPred4 D₀ D ι N X) : ContainsSpecialLinear D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have mvpoly_poly_ideal_mem_lem_34 : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    obtain ⟨v, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem polynomial_rings_eq_of_mvpoly_poly_lem_42 {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, D.ArtinGaloisNs1316 M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.ArtinGaloisNs1316 M (w * j) fun y => eval (s y) Q :=
  ⟨matrix_linear_mem_of_coeff_lem (𝓜 := CoreArithmeticNs3660 D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q, pow_mul]; rfl⟩
theorem polynomial_rings_eq_lem_7418 {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (FinitelyGeneratedOfDegree.submodule_eq_lem_412 (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (FinitelyGeneratedOfDegree.submodule_eq_lem_412 (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((FinitelyGeneratedOfDegree.submodule_eq_lem_412 _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_14 (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, witt_subspace_eq_lem_336, fun y m => (FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_14 (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun core_arithmetic_exists_lem_182 ⟨y, m⟩).trans (FinitelyGeneratedOfDegree.mvpoly_poly_submodule_exists_lem_14 (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (witt_subspace_eq_lem_336 _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [core_arithmetic_exists_lem_182 m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← core_arithmetic_ne_zero_lem_70 y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), matrix_linear_ne_zero_lem_334 i y m]
theorem compact_norm_exists_lem_4 (cn : IsDiffAbsExistsPred) {ζ : IsPolynomialRingsEqPred490 D.n ℝ → ℝ} (b : AbelianHeightsNs314 D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K, C ≤ ζ y * √(matrixMatrixDef_4 D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(matrixMatrixDef_4 D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (linear_recurrence_eq_lem_320 y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem norm_exists_lem_156 (ch : N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (c : ComplexAnalyticNs30 D) : deriv_eq_zero_lem D = c.N := by
  rw [← FinitelyGeneratedOfDegree.polynomial_rings_eq_lem_2998 ch core_arithmetic_le_lem_6338 c, PolynomialRingsNs280.finrankDef_12, FinitelyGeneratedOfDegree.matrix_linear_mem_lem_2534, top_inf_eq]; rfl
theorem matrix_linear_lt_of_norm_lem (lv : F.CanonicalHeights) (fs : MatrixLinearNs1676.IsMatrixNormExistsPred) (p : 0 < M) (d : 3 ∣ M) (polynomial_rings_lt_lem_158 : 0 < w) {r : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (a : ∀ i, D.ArtinGaloisNs1316 M w (z · i))
    (b : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ,
      (∀ i, D.ArtinGaloisNs1316 M w (s · i)) ∧ CoreArithmeticNs146 D.X s ∧ (∀ Γ Y k f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.ArtinGaloisNs1316 M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d polynomial_rings_lt_lem_158 a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨artin_galois_lt_of_sum_lem Finset.univ fun j => (CoreArithmeticNs3660 D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (polynomial_rings_prop_lem_952 lv p) (matrix_linear_lt_lem_86 q)⟩

theorem IsCoreArithmeticEqPred10 (ch : N.PolynomialRingsMapsNs) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (bp : IsTensorLiouvilleExistsPred30)
    (fs : MatrixLinearNs1676.IsMatrixNormExistsPred) (matrix_linear_eq_lem_534 : IsMvpolyPolyAbsExistsPred4) (matrix_linear_eq_zero_lem_412 : IsMatrixLinearExistsPred346) (matrixDetMatrixDef_20 : IsCardExistsPred108) (pr : IsCompactEventuallyPred) : ArtinGaloisStruct224 := by
  intro w₀ p₀ D₀ y₀ t₀ matrix_linear_eq_lem_2250 n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := matrix_linear_eq_lem_534 n
  obtain ⟨c₃, H₃⟩ := matrixDetMatrixDef_20 D₀ matrix_linear_eq_lem_2250.matrix_linear_eq_lem_14106.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : PolynomialRingsNs1260 fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t sum_eq_lem_636 hn complexAnalyticDef_134 _ M p d => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨w, r₁, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z₁, f₁, b₁⟩ := H₁ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := matrix_linear_lt_of_norm_lem lv fs p d polynomial_rings_lt_lem_158 f₁ b₁
  replace H₂ := H₂ D X hn sum_eq_lem_636 complexAnalyticDef_134.2.2.2.2.1 M w s p d polynomial_rings_lt_lem_158 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.ArtinGaloisNs1316 M' k (f i)) => H₃ D ι X _ _ k n f sum_eq_lem_636 hn complexAnalyticDef_134 (polynomial_rings_prop_lem_952 lv p) fun i => matrix_linear_lt_lem_86 (a i)
  replace he := he (X + M + 2) (by omega)
  have core_arithmetic_le_lem_5916 : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have complexAnalyticDef_38 : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have combinatoricsGraphDef_40 : ∀ k f, D.ArtinGaloisNs1316 M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ polynomial_rings_eq_lem_1772 (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.ComplexAnalyticNs154 fun _ => 1 := ((CoreArithmeticNs3660 D).one_mem).1
  refine ⟨⟨sum_eq_lem_636, p, d, complexAnalyticDef_38, le_trans (add_le_add (Nat.mul_le_mul_right _ abelianHeightsDef_260) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => IsCoreArithmeticExistsPred22 (fun i => Fin.cons (z y i) fun p => matrix_eq_lem_36 D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => polynomial_rings_eq_lem_7418 (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (polynomial_rings_eq_of_mvpoly_poly_lem_42 s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (core_arithmetic_le_lem_5916.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => compact_norm_exists_lem_4 cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C complexAnalyticDef_38 combinatoricsGraphDef_40) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul core_arithmetic_le_lem_5916 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ abelianHeightsDef_260)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.ArtinGaloisNs1316 M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := artin_galois_ne_zero_lem_200 poly_prop_of_coeff_lem_4 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v core_arithmetic_eq_lem_15176 using fun p => ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce (β p)
    replace core_arithmetic_eq_lem_15176 := fun p => (core_arithmetic_eq_lem_15176 p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.ComplexAnalyticNs154 g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g matrix_linear_mem_lem_2394 => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g matrix_linear_mem_lem_2394
      obtain ⟨l, hl⟩ := sp f a
      have matrix_linear_eq_lem_9940 : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * matrix_eq_lem_36 D (β p) (z · i) y := fun p => by
        rw [← deriv_eq_lem_210 c matrix_linear_mem_lem_2394 m, core_arithmetic_eq_lem_15176, ← e2 _ (b.2 p), ← core_arithmetic_eq_lem_15176, deriv_eq_lem_210 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((polynomial_rings_iff_lem_422 c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (deriv_eq_lem_210 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, matrix_linear_eq_lem_9940, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (deriv_eq_zero_lem D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((polynomial_rings_iff_lem_422 c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, core_arithmetic_eq_lem_15176, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (compact_norm_exists_lem_4 cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (norm_exists_lem_156 ch core_arithmetic_le_lem_6338 c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C complexAnalyticDef_38 combinatoricsGraphDef_40) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := poly_prop_of_coeff_lem_4 D M p d
    obtain ⟨k', -, matrixLinearDef_580⟩ := b'.full
    have := core_arithmetic_iff_lem_556.1 (matrix_linear_eq_zero_lem_412 D _ _ 0 k f g φ sum_eq_lem_636 (matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_lem_2250.matrix_linear_eq_lem_14106.2.1 complexAnalyticDef_134) (polynomial_rings_prop_lem_952 lv p) (matrix_linear_lt_lem_86 ((zero_add k).symm ▸ a)) (matrix_linear_lt_lem_86 b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (matrixLinearDef_580 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, MatrixLinearNs806.core_arithmetic_le_lem_6248 d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ mvpoly_poly_coeff_le_lem_62).symm

end PureShimura.CoreArithmeticNs3740.J
