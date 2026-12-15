import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
import Proofs.MatrixLinear.PContEq186

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.PolynomialRingsNs1812
open Matrix Complex Filter Topology Set
open MvPolynomial (eval)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {k r : ℕ} {θ θ' θ₁ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f f' φ φ' : IsMatrixDetPrimeExistsPred2 D} {c d : CoreArithmeticNs3204 D} {g : CoreArithmeticNs1920 D.n ℝ}
  {x x' : IsPolynomialRingsEqPred490 D.n ℝ} {S T : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {σ : ℂ ≃+* ℂ}

theorem core_arithmetic_lt_lem_330 (R : Polynomial (MvPolynomial (Fin r) ℂ)) (m : R.Monic) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w z, ‖w‖ ≤ 1 → (R.map (eval w)).eval z = 0 → ‖z‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin r → ℂ) 1).exists_bound_of_continuousOn
    (f := fun w (i : Fin R.natDegree) => eval w (R.coeff i)) (continuous_pi fun i => MvPolynomial.continuous_eval _).continuousOn
  refine ⟨(B.toNNReal + 1 : NNReal), NNReal.coe_nonneg _, fun w z a e => ?_⟩
  have := Polynomial.IsRoot.norm_lt_cauchyBound (m.map (eval w)).ne_zero e
  rw [Polynomial.cauchyBound, (m.map _).leadingCoeff, nnnorm_one, div_one, m.natDegree_map] at this
  refine NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i h => NNReal.coe_le_coe.1 ?_) le_rfl))
  rw [Polynomial.coeff_map]
  exact ((norm_le_pi_norm (fun i : Fin R.natDegree => eval w (R.coeff i)) ⟨i, Finset.mem_range.1 h⟩).trans
    (hB w (mem_closedBall_zero_iff.2 a))).trans (Real.le_coe_toNNReal B)
theorem core_arithmetic_exists_of_log_surj_lem {α β ι : Type} [Zero β] {S : ι → Set α} {ψ : ι → α → β} (h : ∀ i j, EqOn (ψ i) (ψ j) (S i ∩ S j)) :
    ∃ φ, ∀ i, EqOn φ (ψ i) (S i) := by
  classical
  exact ⟨fun x => if h : ∃ i, x ∈ S i then ψ h.choose x else 0, fun i x m =>
    (dif_pos ⟨i, m⟩).trans (h _ _ ⟨Exists.choose_spec (p := fun i => x ∈ S i) _, m⟩)⟩
theorem polynomial_rings_eq_lem_370 (a : CoreArithmeticNs112 D S) (b : CoreArithmeticNs112 D T) : CoreArithmeticNs112 D (S ∩ T) := fun x m => ⟨(a x m.1).1, inter_mem (a x m.1).2 (b x m.2).2⟩
theorem polynomial_rings_ne_zero_lem_456 : CoreArithmeticNs112 D D.X := fun _ m => ⟨m, self_mem_nhdsWithin⟩
theorem polynomial_rings_subset_lem_58 {s t : ℝ} (h : s ≤ t) : matrixLinearDef_486 D x s ⊆ matrixLinearDef_486 D x t := fun _ m => ⟨m.1, m.2.trans_le h⟩
theorem polynomial_rings_eq_lem_6200 (a : CoreArithmeticNs1730 D g) (h : f =ᶠ[𝓝[D.X] (g *ᵥ x)] f') : idealIdealDef D g k f =ᶠ[𝓝[D.X] x] idealIdealDef D g k f' :=
  (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2).eventually h).mono
    fun y e => congrArg (· / D.detDef_26 (g.map ofReal) y ^ k) e
variable (K k θ σ S θ') in
def ConvexMeasureSitesNs2 : Prop := ∀ x ∈ S, ∃ d, ArtinGaloisNs1958 K k θ θ' σ x d

variable (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (schemes_curves_eq_zero_of_diff_on_diff_lem : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (polynomial_rings_eq_lem_4406 : IsCompactNormIffPred)
include cn in
theorem matrix_linear_eq_of_ideal_lem (a : CoreArithmeticNs1730 D g) : EqOn (idealIdealDef D g⁻¹ k (idealIdealDef D g k f)) f D.X := fun y hy => by
  rw [MatrixLinearNs826.K.matrix_eq_lem_2272 cn _ ((cn D).2.1 g a).1 hy, mul_nonsing_inv _ a.1.1, MatrixLinearNs826.K.ideal_iff_lem_122 cn hy]
include cn in
theorem finrankSubmoduleDef_2 (B : ComplexAnalyticNs18 3 k θ) (i : Fin r) : PolynomialRingsNs2058 D k (θ · i) := ⟨(B.2.2.1 i).1, (finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, h, rfl⟩
  refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
  exact (congrArg (D.detDef_26 · y) (Matrix.ext fun _ _ => (ofReal_intCast _).symm)).trans_ne (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.det_eq_lem_310 cn h) y.2).1)⟩
include cn in
theorem norm_exists_lem_110 (G : CoreArithmeticNs1920 D.n ℂ) : ∃ C, ∀ y ∈ D.X, ‖D.detDef_26 G y‖ ≤ C := by
  obtain ⟨C, _, h, -⟩ := (cn D).2.2.2.2
  exact ((isCompact_closedBall (0 : IsPolynomialRingsEqPred490 D.n ℂ) C).exists_bound_of_continuousOn (((continuous_const.mul CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_9996).mul
    continuous_const).add continuous_const).matrix_det.continuousOn).imp fun _ e y m =>
      e _ (mem_closedBall_zero_iff.2 (h y m).2.2.2.2)
include rk in
theorem polynomial_rings_eq_lem_7224 (K : CoreArithmeticNs812 D) (B : ComplexAnalyticNs18 3 k θ) {w : ℕ} (e : k ∣ w) (h : PolynomialRingsNs2058 D w f) {a : CoreArithmeticNs1920 D.n ℚ} (q : PolynomialRingsNs2040 D a) : PolynomialRingsNs2058 D w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) := by
  obtain ⟨j, rfl⟩ := e
  exact ((rk D K k r θ B).1 j f).1 h a q
include mvpoly_poly_le_of_submodule_lem in
theorem lift (B : ComplexAnalyticNs18 3 k θ) {ι : Type} [Finite ι] (w : ι → ℕ) (F : ι → IsMatrixDetPrimeExistsPred2 D) (o : CoreArithmeticNs112 D S) (t : ContractibleSpace S)
    (a : ConvexMeasureSitesNs2 K k θ θ' S c.σ) (m : c.y' ∈ S) (j : K.CombinatoricsGraphNs80 c k θ θ') (h : ∀ i, k ∣ w i ∧ PolynomialRingsNs2058 D (w i) (F i)) : ∃ F' : ι → IsMatrixDetPrimeExistsPred2 D,
      (∀ i, K.J c (w i) (F i) (F' i)) ∧ ∀ x ∈ S, ∃ d, ArtinGaloisNs1958 K k θ θ' c.σ x d ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  have := Fintype.ofFinite ι
  choose u hu using fun i => (h i).1
  obtain rfl : w = fun i => k * u i := funext hu
  exact mvpoly_poly_le_of_submodule_lem D K k r θ B c θ' S ι u F o t a m j fun i => (h i).2
include det_deriv_eq_lem_6
theorem cont_eq_zero_lem (h : K.J d k f f') : K.J d k f φ' ↔ f' =ᶠ[𝓝[D.X] d.y'] φ' := ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).2.2.2.1 φ'
theorem artin_galois_prop_lem_1672 (h : K.J d k f f') : IsMatrixLinearEventuallyPred26 D f' d.y' := ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).2.1
theorem matrix_det_prod_ne_zero_lem (h : K.J d k f f') (a : EqOn f φ D.X) : K.J d k φ f' := by
  obtain ⟨e, -, -, -, -, -, i⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.1
  exact (i _ _ _).2 ((cont_eq_zero_lem det_deriv_eq_lem_6 ((i _ _ _).1 h)).2 (a.eventuallyEq_of_mem self_mem_nhdsWithin))
theorem IsCardProdExistsPred12 (h : K.J d k f f') (o : CoreArithmeticNs112 D S) (m : d.y' ∈ S) (a : EqOn f' φ' S) : K.J d k f φ' :=
  (cont_eq_zero_lem det_deriv_eq_lem_6 h).2 (a.eventuallyEq_of_mem (o _ m).2)
theorem ArtinGaloisNs1958.polynomial_rings_eq_lem_78 (h : ArtinGaloisNs1958 K k θ θ' σ x d) (o : CoreArithmeticNs112 D S) (m : x ∈ S) (a : EqOn θ₁ θ' S) : ArtinGaloisNs1958 K k θ θ₁ σ x d :=
  ⟨h.1, h.2.1, fun i => IsCardProdExistsPred12 det_deriv_eq_lem_6 (h.2.2 i) o (h.2.1.symm ▸ m) fun _ z => (congrFun (a z) i).symm⟩
theorem ConvexMeasureSitesNs2.artin_galois_prop_lem_1672 (a : ConvexMeasureSitesNs2 K k θ θ' S σ) (i : Fin r) : ∀ y ∈ S, IsMatrixLinearEventuallyPred26 D (θ' · i) y := fun y m =>
  (a y m).elim fun _ e => e.2.1 ▸ PolynomialRingsNs1812.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (e.2.2 i)
include schemes_curves_eq_zero_of_diff_on_diff_lem in
theorem polynomial_rings_prop_lem_768 (o : CoreArithmeticNs112 D (S ∩ T)) (p : IsPreconnected (S ∩ T)) (a : ConvexMeasureSitesNs2 K k θ θ' S σ) (b : ConvexMeasureSitesNs2 K k θ θ₁ T σ) (m : x ∈ S ∩ T)
    (e : ∀ i, (θ' · i) =ᶠ[𝓝[D.X] x] (θ₁ · i)) : EqOn θ' θ₁ (S ∩ T) := fun _ z => funext fun i =>
  (schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.2 _ _ o p (fun y u => ⟨a.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i y u.1, b.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i y u.2⟩) x m (e i) z
include rk in
theorem int (B : ComplexAnalyticNs18 3 k θ) {j : ℕ} (h : PolynomialRingsNs2058 D (k * j) f) (σ : ℂ ≃+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x d θ' f', ArtinGaloisNs1958 K k θ θ' σ x d →
    K.J d (k * j) f f' → ‖f' x‖ ≤ C * (1 + ‖θ' x‖) ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, m, e⟩ := (rk D K k r θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  obtain ⟨C, c0, hC⟩ := core_arithmetic_lt_lem_330 _ ((m ()).map (MvPolynomial.map (σ : ℂ →+* ℂ)))
  refine ⟨C, c0, ?_⟩
  rintro _ d θ' f' ⟨rfl, rfl, a⟩ b
  have p : 0 < 1 + ‖θ' d.y'‖ := by positivity
  have s0 := d.ok.2.2.2.1
  have := hC ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) • θ' d.y') ((((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) ^ j * f' d.y') (by
    rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_mul_le_iff₀ p]; linarith) (by
    generalize (((1 + ‖θ' d.y'‖)⁻¹ : ℝ) : ℂ) = t
    have := congrArg (d.σ : ℂ →+* ℂ) ((e (d.σ.symm (t / d.s ^ k)) d.y d.ok.1).2 ()).1
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.map_map, Polynomial.eval_map, ← this]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_
      have := ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (a i)).2.2.1
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, this]
      field_simp
    · simp only [map_mul, map_pow, RingHom.coe_coe, RingEquiv.apply_symm_apply, ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ b).2.2.1, div_pow, pow_mul]
      field_simp)
  rwa [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (inv_pos.2 p).le, inv_pow, inv_mul_le_iff₀' (pow_pos p j)] at this
include cn artinGaloisDef_132
theorem mvpoly_poly_eq_lem_4 (a : CoreArithmeticNs1730 D g) (m : x ∈ D.X) (m' : x' ∈ D.X) (e : g *ᵥ x = d.y) (e' : g *ᵥ x' = d.y') : ∃ d' : CoreArithmeticNs3204 D, d'.σ = d.σ ∧
    d'.y = x ∧ d'.y' = x' ∧ ∀ k f f', K.J d k f f' → K.J d' k (idealIdealDef D g k f) (idealIdealDef D g k f') := by
  have t := ((cn D).2.1 g a).2
  have u : ∀ x ∈ D.X, ∃ e : CoreArithmeticNs3204 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = g *ᵥ x ∧ ∀ k f, IsMatrixLinearEventuallyPred26 D f (g *ᵥ x) → K.J e k (idealIdealDef D g k f) f :=
    fun x m => by
      obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 _ (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.c a) x m _ (t x m)
      refine ⟨e, e1, e2, matrix_linear_eq_lem_9940, fun k f h => (((det_deriv_eq_lem_6 D K e).2.2.2.2.2.2.2.2.1 e1).2 k _ f).2
        ⟨matrix_linear_eq_lem_9940 ▸ h, eventuallyEq_of_mem self_mem_nhdsWithin fun z q => ?_⟩⟩
      rw [matrix_linear_eq_lem_8308, one_pow, one_smul, matrix_linear_eq_lem_662, diff_on_diff_eq_lem_22, (artinGaloisDef_132 D K _ (CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.c a) z q _ (t z q)).1]; rfl
  obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := u x m
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := u x' m'
  obtain ⟨q', s1, s2, witt_subspace_eq_lem_2272, -, -, witt_subspace_eq_lem_3180⟩ := (det_deriv_eq_lem_6 D K q).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, -, -, -, matrix_linear_le_lem_1238⟩ := (det_deriv_eq_lem_6 D K p).2.2.2.2.2.2.2.1 d (e.symm.trans core_arithmetic_ne_zero_lem_70.symm)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -, -, -, complexAnalyticDef_66⟩ := (det_deriv_eq_lem_6 D K v).2.2.2.2.2.2.2.1 q' (by rw [s2, matrix_linear_ne_zero_lem_334, v3, e'])
  exact ⟨w, by rw [abelianHeightsDef_260, v1, s1, p1, witt_subspace_eq_lem_336]; rfl, by rw [complexAnalyticDef_38, v2, p2], by rw [complexAnalyticDef_128, witt_subspace_eq_lem_2272, core_arithmetic_exists_lem_182], fun k f f' h =>
    complexAnalyticDef_66 _ _ _ _ (matrix_linear_le_lem_1238 _ _ _ _ (matrix_linear_le_lem_512 k f (e ▸ ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).1)) h) ((witt_subspace_eq_lem_3180 _ _ _).1 (core_arithmetic_exists_lem_1208 k f' (e' ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 h)))⟩
theorem core_arithmetic_eq_lem_2118 (a : CoreArithmeticNs1730 D g) (d : CoreArithmeticNs3204 D) : ∃ d' : CoreArithmeticNs3204 D, d'.σ = d.σ ∧ d'.y = g *ᵥ d.y ∧ d'.y' = g *ᵥ d.y' ∧
    ∀ k f f', K.J d k (idealIdealDef D g k f) f' → K.J d' k f (idealIdealDef D g⁻¹ k f') :=
  have i : ∀ y, g⁻¹ *ᵥ g *ᵥ y = y := fun y => by rw [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]
  (mvpoly_poly_eq_lem_4 cn det_deriv_eq_lem_6 artinGaloisDef_132 ((cn D).2.1 g a).1 (a.2 _ d.ok.1) (a.2 _ d.ok.2.1) (i _) (i _)).imp fun _ e =>
    ⟨e.1, e.2.1, e.2.2.1, fun k _ _ h => matrix_det_prod_ne_zero_lem det_deriv_eq_lem_6 (e.2.2.2 k _ _ h) (matrix_linear_eq_of_ideal_lem cn a)⟩
theorem polynomial_rings_eq_lem_5442 (a : CoreArithmeticNs1730 D g) (m : x ∈ D.X) (e : d.y' = g *ᵥ x) (h : K.J d k f f') : IsMatrixLinearEventuallyPred26 D (idealIdealDef D g k f') x := by
  obtain ⟨d', -, -, rfl, t⟩ := mvpoly_poly_eq_lem_4 (K := K) (d := d) cn det_deriv_eq_lem_6 artinGaloisDef_132 a (((cn D).2.1 g a).1.2 _ d.ok.1) m
    (by rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]) e.symm
  exact artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (t _ _ _ h)
include schemes_curves_eq_zero_of_diff_on_diff_lem rk mvpoly_poly_le_of_submodule_lem poly_prop_of_coeff_lem_4 polynomial_rings_eq_lem_4406
theorem matrix_linear_eq_lem_192 (B : ComplexAnalyticNs18 3 k θ) {ρ : ℝ} {𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)} (n : D.n < ρ) (artin_galois_mem_lem_526 : 𝒜.Finite) (one : 1 ∈ 𝒜) (j : K.CombinatoricsGraphNs80 c k θ θ')
    (A : ∀ a ∈ 𝒜, PolynomialRingsNs2040 D a ∧ submoduleMatrixMatrixDef_2 a *ᵥ c.y' ∈ matrixLinearDef_486 D c.y' ρ ∧ K.CombinatoricsGraphNs80 c k (polynomialRingsDef_184 D a k θ) (polynomialRingsDef_184 D a k θ')) (o : ConvexMeasureSitesNs2 K k θ θ' (matrixLinearDef_486 D c.y' ρ) c.σ) :
    ∃ θ₂, EqOn θ₂ θ' (matrixLinearDef_486 D c.y' ρ) ∧ ConvexMeasureSitesNs2 K k θ θ₂ (⋃ a ∈ 𝒜, (submoduleMatrixMatrixDef_2 a).mulVec '' matrixLinearDef_486 D c.y' ρ) c.σ := by
  have := artin_galois_mem_lem_526.to_subtype
  have p := c.ok.2.1
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, -, core_arithmetic_le_lem_2942, -⟩ := polynomial_rings_eq_lem_4406 D _ p ρ
  have mvpoly_poly_tot_deg_exists_lem_18 := fun a : 𝒜 => MatrixLinearNs826.K.matrix_linear_mem_lem_54 (A a a.2).1.1
  have op := fun a : 𝒜 => polynomial_rings_eq_lem_4406 D _ ((mvpoly_poly_tot_deg_exists_lem_18 a).2 _ p) ρ
  obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := lift mvpoly_poly_le_of_submodule_lem B (fun _ : 𝒜 × Fin r => k) (fun t => idealIdealDef D (submoduleMatrixMatrixDef_2 t.1.1) k (θ · t.2)) matrix_linear_le_lem_2040 (polynomial_rings_le_lem_1078 n).2 o (polynomial_rings_le_lem_1078 n).1 j
    fun t => ⟨dvd_rfl, polynomial_rings_eq_lem_7224 rk K B dvd_rfl (finrankSubmoduleDef_2 cn B _) (A _ t.1.2).1⟩
  have ok : ∀ a : 𝒜, ConvexMeasureSitesNs2 K k θ (fun x i => idealIdealDef D (submoduleMatrixMatrixDef_2 a.1)⁻¹ k (φ (a, i)) x) (matrixLinearDef_486 D (submoduleMatrixMatrixDef_2 a.1 *ᵥ c.y') ρ) c.σ := fun a x m => by
    obtain ⟨y, q, rfl⟩ := (core_arithmetic_le_lem_1400 _ (mvpoly_poly_tot_deg_exists_lem_18 a)).ge m
    obtain ⟨d, ⟨d1, rfl, -⟩, d2⟩ := h_mem_hyp_3796 y q
    obtain ⟨e, e1, -, e2, matrix_linear_eq_lem_9940⟩ := core_arithmetic_eq_lem_2118 (K := K) cn det_deriv_eq_lem_6 artinGaloisDef_132 (mvpoly_poly_tot_deg_exists_lem_18 a) d
    exact ⟨e, e1.trans d1, e2, fun i => matrix_linear_eq_lem_9940 _ _ _ (d2 (a, i))⟩
  have e1 := fun a : 𝒜 => polynomial_rings_prop_lem_768 det_deriv_eq_lem_6 schemes_curves_eq_zero_of_diff_on_diff_lem (polynomial_rings_eq_lem_370 (op a).1 matrix_linear_le_lem_2040) ((poly_prop_of_coeff_lem_4 D _ ((mvpoly_poly_tot_deg_exists_lem_18 a).2 _ p)).2.2.1 _ p ρ) (ok a) o
    ⟨((op a).2.1 n).1, (A a a.2).2.1⟩ fun i => (polynomial_rings_eq_lem_6200 ((cn D).2.1 _ (mvpoly_poly_tot_deg_exists_lem_18 a)).1 (by
      rw [mulVec_mulVec, nonsing_inv_mul _ (mvpoly_poly_tot_deg_exists_lem_18 a).1.1, one_mulVec]
      exact (cont_eq_zero_lem det_deriv_eq_lem_6 (h_mvpoly_poly_hyp_26 (a, i))).1 ((A a a.2).2.2 i))).trans ((matrix_linear_eq_of_ideal_lem cn (mvpoly_poly_tot_deg_exists_lem_18 a)).eventuallyEq_of_mem self_mem_nhdsWithin)
  have pm := fun a : 𝒜 => (core_arithmetic_le_lem_2942 _ ((mvpoly_poly_tot_deg_exists_lem_18 a).2 _ p)).1 (A a a.2).2.1
  have e2 := fun a : 𝒜 => (e1 a).eventuallyEq_of_mem (polynomial_rings_eq_lem_370 (op a).1 matrix_linear_le_lem_2040 _ ⟨pm a, (polynomial_rings_le_lem_1078 n).1⟩).2
  obtain ⟨ψ, e⟩ := core_arithmetic_exists_of_log_surj_lem fun a b : 𝒜 => polynomial_rings_prop_lem_768 det_deriv_eq_lem_6 schemes_curves_eq_zero_of_diff_on_diff_lem (polynomial_rings_eq_lem_370 (op a).1 (op b).1) ((poly_prop_of_coeff_lem_4 D _ ((mvpoly_poly_tot_deg_exists_lem_18 a).2 _ p)).2.2.1 _ ((mvpoly_poly_tot_deg_exists_lem_18 b).2 _ p) ρ)
    (ok a) (ok b) ⟨pm a, pm b⟩ fun i => ((e2 a).trans (e2 b).symm).mono fun _ z => congrFun z i
  refine ⟨ψ, fun x m => ?_, fun x m => ?_⟩
  · have : x ∈ matrixLinearDef_486 D (submoduleMatrixMatrixDef_2 (1 : CoreArithmeticNs1920 D.n ℚ) *ᵥ c.y') ρ := by rwa [L.matrix_eq_lem_870, one_mulVec]
    exact (e ⟨1, one⟩ this).trans (e1 ⟨1, one⟩ ⟨this, m⟩)
  · obtain ⟨a, q, m⟩ := mem_iUnion₂.1 m
    have := (core_arithmetic_le_lem_1400 _ (mvpoly_poly_tot_deg_exists_lem_18 ⟨a, q⟩)).le m
    exact (ok ⟨a, q⟩ x this).imp fun d z => ArtinGaloisNs1958.polynomial_rings_eq_lem_78 det_deriv_eq_lem_6 z (op _).1 this (e ⟨a, q⟩)

theorem tot_deg_le_lem_164 : IsComplexAnalyticExistsPred4 := fun D K k r θ B c θ' r₀ l 𝒜 n l1 artin_galois_mem_lem_526 one j A IsNormLePred22 o => by
  have p := c.ok.2.1
  have abelianHeightsDef_526 : 0 < r₀ := (Nat.cast_nonneg _).trans_lt n
  have le : ∀ m : ℕ, r₀ ≤ l ^ m * r₀ := fun m => le_mul_of_one_le_left abelianHeightsDef_526.le (one_le_pow₀ l1.le)
  have op := fun ρ => (polynomial_rings_eq_lem_4406 D _ p ρ).1
  have p0 := ((polynomial_rings_eq_lem_4406 D _ p r₀).2.1 n).1
  have mvpoly_poly_tot_deg_exists_lem_18 := fun a q => MatrixLinearNs826.K.matrix_linear_mem_lem_54 (A a q).1.1
  have combinatoricsGraphDef_306 : ∀ {θ₁}, EqOn θ₁ θ' (matrixLinearDef_486 D c.y' r₀) → K.CombinatoricsGraphNs80 c k θ θ₁ ∧ ∀ a ∈ 𝒜, K.CombinatoricsGraphNs80 c k (polynomialRingsDef_184 D a k θ) (polynomialRingsDef_184 D a k θ₁) := fun e =>
    ⟨(ArtinGaloisNs1958.polynomial_rings_eq_lem_78 det_deriv_eq_lem_6 ⟨rfl, rfl, j⟩ (op _) p0 e).2.2, fun a q i => (cont_eq_zero_lem det_deriv_eq_lem_6 ((A a q).2.2 i)).2 (polynomial_rings_eq_lem_6200 (mvpoly_poly_tot_deg_exists_lem_18 a q)
      (eventuallyEq_of_mem (op _ _ (A a q).2.1).2 fun _ z => (congrFun (e z) i).symm))⟩
  choose t t1 t2 using show ∀ m : ℕ, ∃ θ₁, EqOn θ₁ θ' (matrixLinearDef_486 D c.y' r₀) ∧ ConvexMeasureSitesNs2 K k θ θ₁ (matrixLinearDef_486 D c.y' (l ^ m * r₀)) c.σ from fun m => by
    induction m with
    | zero => exact ⟨θ', eqOn_refl _ _, by rwa [pow_zero, one_mul]⟩
    | succ m ih =>
      obtain ⟨θ₁, a, b⟩ := ih
      obtain ⟨θ₂, u, v⟩ := matrix_linear_eq_lem_192 cn det_deriv_eq_lem_6 artinGaloisDef_132 schemes_curves_eq_zero_of_diff_on_diff_lem rk mvpoly_poly_le_of_submodule_lem poly_prop_of_coeff_lem_4 polynomial_rings_eq_lem_4406 B (n.trans_le (le m)) artin_galois_mem_lem_526 one (combinatoricsGraphDef_306 a).1
        (fun x q => ⟨(A x q).1, polynomial_rings_subset_lem_58 (le m) (A x q).2.1, (combinatoricsGraphDef_306 a).2 x q⟩) b
      exact ⟨θ₂, (u.mono (polynomial_rings_subset_lem_58 (le m))).trans a, fun x q => v x (IsNormLePred22 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))⟩
  obtain ⟨ψ, e⟩ := core_arithmetic_exists_of_log_surj_lem fun a b => polynomial_rings_prop_lem_768 det_deriv_eq_lem_6 schemes_curves_eq_zero_of_diff_on_diff_lem (polynomial_rings_eq_lem_370 (op _) (op _)) (by
    have := (poly_prop_of_coeff_lem_4 D _ p).2.2.1 _ p (min (l ^ a * r₀) (l ^ b * r₀))
    rw [inter_self] at this
    exact (Set.ext fun y => (and_congr_right' lt_min_iff).trans and_and_left : matrixLinearDef_486 D _ _ = matrixLinearDef_486 D _ _ ∩ matrixLinearDef_486 D _ _) ▸ this)
    (t2 a) (t2 b) ⟨polynomial_rings_subset_lem_58 (le a) p0, polynomial_rings_subset_lem_58 (le b) p0⟩ fun i =>
      eventuallyEq_of_mem (op _ _ p0).2 fun _ z => congrFun ((t1 a z).trans (t1 b z).symm) i
  obtain ⟨C, hC⟩ := (polynomial_rings_eq_lem_4406 D _ p 0).2.2.2.2.2
  have ex : ∀ y ∈ D.X, ∃ m : ℕ, l ^ m ≤ (|C| / r₀ + 1) * (1 + ‖y‖) ^ 2 ∧ y ∈ matrixLinearDef_486 D c.y' (l ^ (m + 1) * r₀) := fun y q => by
    have a : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))
    refine (exists_nat_pow_near (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) a) l1).imp
      fun m z => ⟨z.1, polynomial_rings_subset_lem_58 (le_trans ?_ (mul_le_mul_of_nonneg_right z.2.le abelianHeightsDef_526.le)) (hC y q).1⟩
    rw [mul_right_comm, add_mul, div_mul_cancel₀ _ abelianHeightsDef_526.ne']
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity)
  have ok : ConvexMeasureSitesNs2 K k θ ψ D.X c.σ := fun y q => (ex y q).elim fun m z => (t2 _ y z.2).imp fun d u => ArtinGaloisNs1958.polynomial_rings_eq_lem_78 det_deriv_eq_lem_6 u (op _) z.2 (e _)
  have e0 : EqOn ψ θ' (matrixLinearDef_486 D c.y' r₀) := ((e 0).mono (polynomial_rings_subset_lem_58 (le 0))).trans (t1 0)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a ∈ 𝒜, ∀ i, ∀ x ∈ D.X, ‖ψ (submoduleMatrixMatrixDef_2 a *ᵥ x) i‖ ≤ E * (1 + ‖ψ x‖) := by
    refine (((eventually_all_finite artin_galois_mem_lem_526).2 fun a q => eventually_all.2 fun i => ?_ : ∀ᶠ E : ℝ in atTop, _)).exists
    have matrixLinearDef_666 := polynomial_rings_eq_lem_7224 rk K B dvd_rfl (finrankSubmoduleDef_2 cn B i) (A a q).1
    obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := lift mvpoly_poly_le_of_submodule_lem B (fun _ : Unit => k) _ polynomial_rings_ne_zero_lem_456 (poly_prop_of_coeff_lem_4 D _ p).2.1 ok p (combinatoricsGraphDef_306 e0).1 fun _ => ⟨dvd_rfl, matrixLinearDef_666⟩
    have := (schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.2 _ _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun y z => ⟨(h_mem_hyp_3796 y z).elim fun d u => u.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (u.2 ()),
      (ok _ ((mvpoly_poly_tot_deg_exists_lem_18 a q).2 y z)).elim fun d u => polynomial_rings_eq_lem_5442 cn det_deriv_eq_lem_6 artinGaloisDef_132 (mvpoly_poly_tot_deg_exists_lem_18 a q) z u.2.1 (u.2.2 i)⟩) _ p ((cont_eq_zero_lem det_deriv_eq_lem_6 (h_mvpoly_poly_hyp_26 ())).1 ((combinatoricsGraphDef_306 e0).2 a q i))
    obtain ⟨F, linear_recurrence_eq_lem_96, hF⟩ := int (K := K) (j := 1) det_deriv_eq_lem_6 rk B (by rw [mul_one]; exact matrixLinearDef_666) c.σ
    obtain ⟨G, hG⟩ := norm_exists_lem_110 cn ((submoduleMatrixMatrixDef_2 a).map ofReal)
    refine (eventually_ge_atTop (F * G ^ k)).mono fun E u x z => le_trans ?_ (mul_le_mul_of_nonneg_right u (by positivity))
    obtain ⟨d, d1, d2⟩ := h_mem_hyp_3796 x z
    have v := hF x d _ _ d1 (by rw [mul_one]; exact d2 ())
    rw [this z, idealIdealDef, norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k (MatrixLinearNs826.K.IsAbsPropPred42 cn (mvpoly_poly_tot_deg_exists_lem_18 a q) z).1)), pow_one, norm_pow] at v
    rw [mul_right_comm]
    exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG x z) k) (by positivity))
  obtain ⟨T, c1, c2, matrix_linear_eq_lem_12938⟩ := (polynomial_rings_eq_lem_4406 D _ p r₀).2.2.2.1 _ (lt_add_one r₀)
  obtain ⟨F, hF⟩ := c1.exists_bound_of_continuousOn (f := ψ) (continuousOn_pi.2 fun i y z =>
    ((schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.1 y (matrix_linear_eq_lem_12938 z).1 (ok.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i y (matrix_linear_eq_lem_12938 z).1)).1.mono fun _ z => (matrix_linear_eq_lem_12938 z).1)
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt (1 + |E|) l1
  have matrixLinearDef_1292 : ∀ m : ℕ, ∀ y ∈ matrixLinearDef_486 D c.y' (l ^ m * r₀), 1 + ‖ψ y‖ ≤ (1 + |F|) * (l ^ m) ^ u := fun m => by
    induction m with
    | zero => exact fun y z => by simpa using (hF y (c2 (by simpa using z))).trans (le_abs_self F)
    | succ m ih =>
      intro y z
      obtain ⟨a, q, x, v, rfl⟩ := mem_iUnion₂.1 (IsNormLePred22 _ (le m) (by rwa [← mul_assoc, ← pow_succ']))
      have := (pi_norm_le_iff_of_nonneg (x := ψ (submoduleMatrixMatrixDef_2 a *ᵥ x)) (by positivity)).2 fun i => (hE a q i x v.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity))
      rw [pow_succ, mul_pow, ← mul_assoc]
      exact le_trans (by nlinarith [norm_nonneg (ψ x)]) (mul_le_mul (ih x v) hu.le (by positivity) (by positivity))
  refine ⟨ψ, e0, fun i => ⟨(schemes_curves_eq_zero_of_diff_on_diff_lem D _).1.2 (ok.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i), (1 + |F|) * ((|C| / r₀ + 1) * l) ^ u, 2 * u, fun y q => ?_⟩, ok⟩
  obtain ⟨m, a, b⟩ := ex y q
  refine ((norm_le_pi_norm (ψ y) i).trans (le_add_of_nonneg_left zero_le_one)).trans ((matrixLinearDef_1292 _ y b).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow, mul_right_comm, pow_succ]
  gcongr

end PureShimura.MatrixLinearNs826.PolynomialRingsNs1812
