import Proofs.PolynomialRings.PolynomialRingsNs1004IdealSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004
open MvPolynomial Matrix W W.PolynomialRingsNs1122 PolynomialRingsNs1568.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def MatrixLinearNs120 (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬PolynomialRingsNs756 Y z a g ∧
  ∀ x ∈ MatrixLinearNs332 Y 1 z, eval (idealSumDef a x) g * x i = eval (idealSumDef a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def core_arithmetic_exists_lem_920 (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem mvpoly_poly_eq_lem_994 (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem card_norm_sum_le_lem_8 (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : core_arithmetic_exists_lem_920 p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev core_arithmetic_exists_lem_920

theorem deriv_val_exists_of_mvpoly_poly_lem [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → MatrixLinearNs2886 (Option τ) d → ℂ) (core_arithmetic_eq_lem_15176 : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, PolynomialRingsNs756 Y z a (G (v a))) (a) (ha : ¬PolynomialRingsNs756 Y z a (pderiv none (G (v a)))) : MatrixLinearNs120 Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => core_arithmetic_prop_of_inj_lem_8 a ((fun i => a (none, i)) + t • Pi.single i 1)
  have matrix_linear_eq_lem_4104 : b 0 = a := by simp only [b, zero_smul, add_zero, diff_lt_lem]
  have mvpoly_poly_eq_lem_1986 : Differentiable ℂ b := (mvpoly_poly_diff_exists_lem a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (idealSumDef (b t) x) F) (core_arithmetic_exists_lem_920 (idealSumDef a x) F * x i) 0 := fun F => by
    have e : ∀ t, idealSumDef (b t) x none = idealSumDef a x none + t * x i := fun t => by
      simp [idealSumDef, b, core_arithmetic_prop_of_inj_lem_8, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((coreArithmeticDef_62 F (idealSumDef a x ∘ some)).hasDerivAt (idealSumDef a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (idealSumDef a x none)) (by simp)
    rw [← poly_deriv_ne_zero_of_mvpoly_lem_4, mvpoly_poly_nat_deg_le_lem_56, ← card_norm_sum_le_lem_8] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (mvpoly_poly_nat_deg_le_lem_56 F (idealSumDef (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (mvpolyPolyDef_182 μ)).fun_mul (((core_arithmetic_eq_lem_15176 μ).comp mvpoly_poly_eq_lem_1986) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (mvpoly_poly_exists_lem_150 (idealSumDef (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← card_norm_sum_le_lem_8, combinatorics_graph_eq_of_mvpoly_poly_lem_42, mvpoly_poly_exists_lem_150, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, matrix_linear_eq_lem_4104]
  ring

theorem matrix_linear_prop_of_matrix_lem {e Δ N : ℕ} [IsDomain (PolynomialRingsNs1660 Y 1 z)] (hd : PolynomialRingsLemmasNs Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[MatrixLinearNs332 Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ MatrixLinearNs332 Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (MatrixLinearNs2886 (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ PolynomialRingsNs1822 Y z (M ·) ∧ AlgebraicIndependent ℂ (schemesCurvesDef_666 Y z (M ·)) ∧
      MatrixLinearNs120 Y z (M ·) ∧ ∃ v : MatrixLinearNs2886 _ d → ℂ, PolynomialRingsNs756 Y z (M ·) (G v) ∧ core_arithmetic_exists_lem_920 (idealSumDef (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := card_exists_lem_16 (α := Option (Fin (e + 1)) × κ) (ι := MatrixLinearNs332 Y 1 z) (κ := MatrixLinearNs2886 _ d)
    (fun a x μ => eval (idealSumDef a x.1) (mvpolyPolyDef_182 μ)) d fun x μ => by exact tot_deg_sum_eq_of_mvpoly_poly_lem (abelian_heights_eq_lem_2062 μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, PolynomialRingsNs756 Y z a (G (v k a)) := fun k a x hx => (mvpoly_poly_exists_lem_150 _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → PolynomialRingsNs756 Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ linear_recurrence_eq_lem_228 => by
    obtain ⟨w, rfl⟩ := supp_coeff_eq_of_mvpoly_poly_lem_4 f1
    simp only [combinatorics_graph_eq_of_mvpoly_poly_lem_42] at linear_recurrence_eq_lem_228 ⊢
    exact v3 a ha w (fun x => (mvpoly_poly_exists_lem_150 (idealSumDef a x.1) w).symm.trans (f2 x x.2)) _ linear_recurrence_eq_lem_228
  obtain ⟨F, linear_recurrence_eq_lem_96, f1, -, f2⟩ := count_2 hd 1 (L a₀) fun o => by cases o <;> exact polynomial_rings_eq_lem_7448 a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from mvpoly_poly_deriv_exists_lem_26] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (mvpoly_poly_card_exists_lem_24 F linear_recurrence_eq_lem_96).1.both (y := Pi.single none 1) (mvpoly_poly_card_exists_lem_24 F linear_recurrence_eq_lem_96).2.choose_spec (p1.cont_eq_lem.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, linear_recurrence_eq_lem_486⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (ArtinGaloisNs3004.matrix_linear_eq_of_matrix_lem (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [sum_exists_of_mvpoly_poly_lem_4]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (mvpoly_poly_eq_of_lin_indep_lem_2.1 (surj_iff_of_mvpoly_poly_lem.2 f2) _ (matrix_eq_lem_2082 x hx (c none)))
      cases o <;> simp [idealSumDef, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [mvpoly_poly_eq_lem_994, sum_exists_of_mvpoly_poly_lem_4]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : CombinatoricsGraphNs812 (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [combinatorics_graph_eq_of_mvpoly_poly_lem_42]
    exact CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 _ fun μ => ((CombinatoricsGraphNs812.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := polynomial_rings_prop_of_mvpoly_poly_lem_138 _ l1.cont_eq_lem fun a ha => ⟨_, mvpoly_poly_submodule_eq_lem_4 _, mvpoly_poly_eq_lem_994 _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := core_arithmetic_eq_lem_236 h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 linear_recurrence_eq_lem_486)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨witt_subspace_eq_lem_336, b₀, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_card_exists_lem_24 (∏ x ∈ (n1.convex_measure_eq_lem_120 (idealSumDef a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := witt_subspace_eq_lem_336.both (y := fun i => a₁ (none, i)) core_arithmetic_exists_lem_182 (p1.cont_eq_lem.comp (mvpoly_poly_diff_exists_lem a₁).continuous) (by
    rw [Function.comp, diff_lt_lem]; exact left_ne_zero_of_mul a1)
  have polynomial_rings_not_lem_24 : PolynomialRingsNs1822 Y z (core_arithmetic_prop_of_inj_lem_8 a₁ b) := n1
  obtain ⟨n, m1, H, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := poly_deriv_ne_zero_lem hd polynomial_rings_not_lem_24 (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at mvpoly_poly_eq_lem_1986
    refine Finset.prod_ne_zero_iff.1 mvpoly_poly_eq_lem_1986 x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [idealSumDef, core_arithmetic_prop_of_inj_lem_8, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (polynomial_rings_not_lem_24.mvpoly_poly_eq_lem_20 _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, linear_recurrence_eq_lem_500⟩ := key _ polynomial_rings_eq_lem_4406 (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using log_sum_prod_exists_lem.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, abelian_heights_eq_lem_2914 x hx, zero_mul]) (core_arithmetic_exists_lem_920 (idealSumDef (core_arithmetic_prop_of_inj_lem_8 a₁ b) x₀)) (by
      rw [card_norm_sum_le_lem_8, pderiv_mul, map_add, map_mul, map_mul, abelian_heights_eq_lem_2914 _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero val_fld_1812 (pow_ne_zero _ ho))
  have sqrtNormIntegralDef : CombinatoricsGraphNs812 (d + N * d) fun a => core_arithmetic_exists_lem_920 (idealSumDef a x₀) (G (v k₂ a)) := by
    simp only [combinatorics_graph_eq_of_mvpoly_poly_lem_42]
    simp only [card_norm_sum_le_lem_8]
    exact CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 _ fun μ => ((tot_deg_sum_eq_of_mvpoly_poly_lem (abelian_heights_eq_lem_2062 μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, polynomial_rings_le_lem_1128⟩ := l1.both linear_recurrence_eq_lem_486 sqrtNormIntegralDef.cont_eq_lem linear_recurrence_eq_lem_500
  obtain ⟨M, val_fld_5106, val_fld_2816⟩ := (l1.mul sqrtNormIntegralDef).polynomial_rings_eq_of_mvpoly_poly_lem_4 (mul_ne_zero a3 polynomial_rings_le_lem_1128)
  have convexMeasureDef_106 := nn _ (left_ne_zero_of_mul val_fld_2816)
  exact ⟨M, val_fld_5106, convexMeasureDef_106, (mvpoly_poly_nat_deg_iff_lem _ _ a2.propIndicator convexMeasureDef_106 0).1, deriv_val_exists_of_mvpoly_poly_lem (v k₂) (fun μ x => ((v1 k₂ μ).matrix_linear_eq_lem_6810 x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul val_fld_2816 ((card_norm_sum_le_lem_8 _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul val_fld_2816⟩

theorem abs_sum_ne_zero_lem {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem mvpoly_poly_ne_zero_lem_316 [IsDomain (PolynomialRingsNs1660 Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : PolynomialRingsNs1822 Y z a) (ind : AlgebraicIndependent ℂ (schemesCurvesDef_666 Y z a))
    (pr : MatrixLinearNs120 Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : PolynomialRingsNs756 Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (schemesCurvesDef_666 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (PolynomialRingsNs1660 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (PolynomialRingsNs1660 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (PolynomialRingsNs1660 Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (ConvexMeasureNs736 Y 1 z (L a none)) = ConvexMeasureNs736 Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have witt_subspace_eq_lem_336 : ConvexMeasureNs736 Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((mvpoly_poly_weighted_homog_iff_lem_2 hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := cond_2 (P := MvPolynomial τ ℂ) (ConvexMeasureNs736 Y 1 z (L a none)) (fun i => ConvexMeasureNs736 Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, matrixLinearDef_936, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt mvpoly_poly_eq_of_lin_indep_lem_2.1 matrixLinearDef_936, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, polynomial_rings_iff_of_mvpoly_poly_lem_54]
    intro x hx
    rw [map_sub, map_mul, mvpoly_poly_eq_lem_320, mvpoly_poly_eq_lem_320, eval_X, e x hx, sub_self]) _ ((tr F).trans (mvpoly_poly_eq_of_lin_indep_lem_2.2 f2)) (ConvexMeasureNs736 Y 1 z P) _ witt_subspace_eq_lem_336 (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (ConvexMeasureNs736 Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : ConvexMeasureNs736 Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (mvpoly_poly_weighted_homog_iff_lem_2 (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [abs_sum_ne_zero_lem, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (PolynomialRingsNs1660 Y 1 z))) h4
    have core_arithmetic_exists_lem_182 := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (PolynomialRingsNs1660 Y 1 z)))).2 witt_subspace_eq_lem_336
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (ConvexMeasureNs736 Y 1 z P)) core_arithmetic_exists_lem_182, abs_sum_ne_zero_lem] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ core_arithmetic_exists_lem_182))
  obtain ⟨r, rfl⟩ := surj_eq_lem_46 r
  rw [← deriv_eq_of_mvpoly_poly_lem_218, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, surj_iff_of_mvpoly_poly_lem, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [poly_eq_of_mvpoly_lem_60 Y 1 z ((polynomial_rings_eq_of_mvpoly_poly_lem_730 a f1.pderiv).mul hP), map_mul (cone_2 Y 1 z), Pi.mul_apply, poly_eq_of_mvpoly_lem_60 Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, matrix_linear_prop_of_zmod_lem_10, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem deriv_card_coeff_exists_lem [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : MatrixLinearNs2886 (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (mvpolyPolyDef_182 μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (abs_sum_prod_mem_lem_20 μ).le) ?_
    conv_rhs => rw [← abs_sum_prod_mem_lem_20 μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [mvpolyPolyDef_182, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem deriv_card_coeff_prop_lem [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : MatrixLinearNs2886 (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, CombinatoricsGraphNs186 B (w μ)) (ν : κ →₀ ℕ) : CombinatoricsGraphNs186 (Fintype.card (MatrixLinearNs2886 (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : MatrixLinearNs2886 _ d => deriv_card_coeff_exists_lem M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 (B' := Fintype.card (MatrixLinearNs2886 (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, combinatorics_graph_eq_of_mvpoly_poly_lem_42]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem IsCoreArithmeticExistsPred22 {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem ExpStruct28 [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : CoreArithmeticNs3798 Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (MatrixLinearNs2886 (Option τ) d) = N) (v : MatrixLinearNs2886 _ d → ℂ) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs756 Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : MatrixLinearNs2886 _ d → ℂ, PolynomialRingsNs756 Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      CombinatoricsGraphNs186 (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.matrix_linear_nonempty_lem_12
  choose! l convexMeasureDef_642 l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ MatrixLinearNs332 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := MatrixLinearNs852.matrix_linear_eq_lem_8390 S _ (fun y (μ : MatrixLinearNs2886 _ d) => eval (idealSumDef (M ·) (l y • z y)) (mvpolyPolyDef_182 μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [mvpolyPolyDef_182, eval_monomial, one_mul, Finsupp.prod_pow]
      refine MatrixLinearNs852.mono (MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => MatrixLinearNs852.pow ?_ _) ?_
      · simpa [idealSumDef] using MatrixLinearNs852.matrix_linear_prop_of_mvpoly_poly_lem_16 Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, abs_sum_prod_mem_lem_20])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (mvpoly_poly_exists_lem_150 _ v).symm.trans (core_arithmetic_eq_lem_15176 _ (zc y y.2))
  rw [combinatorics_graph_eq_of_mvpoly_poly_lem_42] at h0
  obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, polynomial_rings_lt_lem_158⟩ := IsCoreArithmeticExistsPred22 sp h0
  rw [← combinatorics_graph_eq_of_mvpoly_poly_lem_42] at polynomial_rings_lt_lem_158
  refine ⟨w, mvpoly_poly_eq_of_lin_indep_lem_2.1 ((mvpoly_poly_weighted_homog_iff_lem_2 (polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (mvpoly_poly_submodule_eq_lem_4 w))).2 (s2 d hQ _ (polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (mvpoly_poly_submodule_eq_lem_4 w)) fun y hy => ?_)), polynomial_rings_lt_lem_158, fun ν => ?_⟩
  · have := (mvpoly_poly_exists_lem_150 _ w).trans (abelianHeightsDef_260 ⟨y, hy⟩)
    rw [cont_eq_lem_190, polynomial_rings_eq_of_mvpoly_poly_lem_856 (mvpoly_poly_submodule_eq_lem_4 w)] at this
    rw [mvpoly_poly_eq_lem_320]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (convexMeasureDef_642 y hy))
  · have := deriv_card_coeff_prop_lem M D hM w complexAnalyticDef_38 ν
    rwa [hN] at this

theorem abelian_heights_le_lem_14 (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (linear_recurrence_eq_lem_476 : 0 ≤ k) (matrix_linear_eq_lem_4104 : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (polynomial_rings_le_lem_1128 : B ≤ W)
    (polynomial_rings_le_lem_1056 : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have polynomial_rings_lt_lem_158 : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg polynomial_rings_lt_lem_158 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem artin_galois_eq_lem_8180 : IsValExistsPred110 := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (MatrixLinearNs2886 (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_abs_le_lem_28 _ d).trans (d2 _ (by simp))
  have core_arithmetic_le_lem_3474 := d2 1 (by omega)
  have combinatorics_graph_eq_lem_3330 := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have matrix_eq_zero_lem_198 : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have abelianHeightsDef_260 : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have complexAnalyticDef_38 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have wittMvpolyPolyDef_84 : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at core_arithmetic_le_lem_3474
  have hW := abelian_heights_le_lem_14 N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) complexAnalyticDef_38)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) complexAnalyticDef_38) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, CombinatoricsGraphNs186 (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := hs y y.2
    have : IsDomain (PolynomialRingsNs1660 Y 1 z) := mvpoly_poly_iff_lem_90 h.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 ⟨y, y.2⟩
    rw [← mvpoly_poly_abs_iff_lem, ← p2] at core_arithmetic_iff_lem_736
    obtain ⟨M, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, v, val_fld_5106, val_fld_2816⟩ := matrix_linear_prop_of_matrix_lem h.deg p1 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 (p2 ▸ core_arithmetic_ne_zero_lem_70) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, matrix_linear_le_lem_2088⟩ := ExpStruct28 h hB (by omega) M _ m1 hN v val_fld_5106 _ val_fld_2816
    exact ⟨_, by rw [mvpoly_poly_eq_lem_320, ← p2, ← card_norm_sum_le_lem_8]; exact t2, polynomial_rings_eq_of_mvpoly_poly_lem_730 _ (mvpoly_poly_submodule_eq_lem_4 w).pderiv, fun μ => MatrixLinearNs852.mono (matrix_linear_le_lem_2088 μ) (by push_cast; exact hW),
      mvpoly_poly_ne_zero_lem_316 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 (mvpoly_poly_submodule_eq_lem_4 w) t1⟩
  obtain ⟨m, m1, I, ⟨J, mvpolyPolyDef_950⟩, core_arithmetic_eq_lem_9840⟩ := sum_eq_of_lin_indep_lem_2 (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J matrix_eq_zero_lem_168 =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) matrix_eq_zero_lem_168
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) combinatorics_graph_eq_lem_3330))) wittMvpolyPolyDef_84, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_9840 J mvpolyPolyDef_950 ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004
