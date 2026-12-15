import Proofs.MatrixLinear.MatrixLinearNs2740CombinatoricsGraph12
import Proofs.CoreArithmetic.KCoreArithmeticEqPart12
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs826.CoreArithmeticNs2178
open Matrix Complex Filter Topology PureShimura.L MatrixLinearNs636
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {k w : ℕ} {f f' φ : IsMatrixDetPrimeExistsPred2 D} {c d : CoreArithmeticNs3204 D} {g : CoreArithmeticNs1920 D.n ℝ} {u m : CoreArithmeticNs1920 D.n ℂ} {x y z : IsPolynomialRingsEqPred490 D.n ℝ}
  (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (artinGaloisDef_132 : IsArtinGaloisEqPred1432) (det_deriv_eq_lem_6 : IsBijIffPred)

theorem poly_eq_of_mvpoly_lem_166 (h : y ∈ D.X) : N.IsTensorLiouvilleMemPred2 D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem core_arithmetic_eq_lem_4016 {e} (he : IsSubmoduleEqZeroPred6 D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.IsTensorLiouvilleMemPred2 D u x y) : N.IsTensorLiouvilleMemPred2 D m x y := by
  have : ∀ u : CoreArithmeticNs1920 D.n ℂ, u *ᵥ mvpoly_poly_eq_lem_10 x = (u * e.map ofReal) *ᵥ mvpoly_poly_eq_lem_10 x := fun u => by rw [← mulVec_mulVec, ← matrix_linear_eq_of_matrix_lem_1158, he.1 x hx]
  rwa [N.IsTensorLiouvilleMemPred2, this, ← h, ← this]
theorem core_arithmetic_iff_lem_1062 (a : CoreArithmeticNs1730 D g) : N.MatrixLinearNs34 D (g.map ofReal) := matrix_det_eq_lem_208 ofRealHom a.1
section
include artinGaloisDef_260
theorem core_arithmetic_eq_lem_9512 (hx : x ∈ D.X) (a : N.MatrixLinearNs34 D u) (b : N.MatrixLinearNs34 D m) (t : N.IsTensorLiouvilleMemPred2 D u x y) : N.IsTensorLiouvilleMemPred2 D m y z ↔ N.IsTensorLiouvilleMemPred2 D (m * u) x z :=
  (((artinGaloisDef_260 D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem artin_galois_exists_lem_722 (hx : x ∈ D.X) (a : N.MatrixLinearNs34 D u) (t : N.IsTensorLiouvilleMemPred2 D u x y) : N.IsTensorLiouvilleMemPred2 D u⁻¹ y x :=
  (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx a (det_eq_lem_222 a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact poly_eq_of_mvpoly_lem_166 hx)
include cn artinGaloisDef_132 K
theorem core_arithmetic_eq_lem_14034 (hx : x ∈ D.X) (a : N.MatrixLinearNs34 D u) (b : N.MatrixLinearNs34 D m) (t : N.IsTensorLiouvilleMemPred2 D u x y) (t' : N.IsTensorLiouvilleMemPred2 D m y z) :
    diff_on_diff_eq_lem_22 D u w (diff_on_diff_eq_lem_22 D m w f) x = diff_on_diff_eq_lem_22 D (m * u) w f x := by
  rw [diff_on_diff_eq_lem_22, diff_on_diff_eq_lem_22, diff_on_diff_eq_lem_22, (artinGaloisDef_132 D K u a x hx y t).1, (artinGaloisDef_132 D K m b y t.1 z t').1,
    (artinGaloisDef_132 D K _ (core_arithmetic_eq_lem_12912 b a) x hx z ((core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn artinGaloisDef_132 K
theorem compact_eventually_lem (a : CoreArithmeticNs1730 D g) (hx : x ∈ D.X) : diff_on_diff_eq_lem_22 D (g.map ofReal) w f x = idealIdealDef D g w f x := by
  rw [diff_on_diff_eq_lem_22, (artinGaloisDef_132 D K _ (core_arithmetic_iff_lem_1062 a) x hx _ (((cn D).2.1 g a).2 x hx)).1, idealIdealDef]
theorem core_arithmetic_eventually_of_compact_lem (a : CoreArithmeticNs1730 D g) {T W} (t : IsCompact T) (core_arithmetic_eq_lem_9912 : T ⊆ D.X) (o : CoreArithmeticNs112 D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.MatrixLinearNs34 D m → ∀ x ∈ T, N.IsTensorLiouvilleMemPred2 D m x (matrix_linear_eq_lem_120 D m x) ∧ matrix_linear_eq_lem_120 D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.MatrixLinearNs34 D m → N.IsTensorLiouvilleMemPred2 D m x (matrix_linear_eq_lem_120 D m x) ∧ matrix_linear_eq_lem_120 D m x ∈ W)
    fun y hy => by
      have := (artinGaloisDef_132 D K _ (core_arithmetic_iff_lem_1062 a) y (core_arithmetic_eq_lem_9912 hy) _ (((cn D).2.1 g a).2 y (core_arithmetic_eq_lem_9912 hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (core_arithmetic_eq_lem_9912 hx) b
end
include artinGaloisDef_132 K in
theorem mvpoly_poly_coeff_le_lem_158 (a : N.MatrixLinearNs34 D u) (hx : x ∈ D.X) (t : N.IsTensorLiouvilleMemPred2 D u x y) {P : IsPolynomialRingsEqPred490 D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.IsTensorLiouvilleMemPred2 D u z (matrix_linear_eq_lem_120 D u z) ∧ P (matrix_linear_eq_lem_120 D u z) :=
  ((artinGaloisDef_132 D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include det_deriv_eq_lem_6
theorem cont_eq_zero_lem (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem artin_galois_prop_lem_1672 (h : K.J d k f f') : IsMatrixLinearEventuallyPred26 D f' d.y' := ((det_deriv_eq_lem_6 D K d).2.2.2.1 k f f' h).2.1
theorem mvpoly_poly_eq_lem (d : CoreArithmeticNs3204 D) (a : N.MatrixLinearNs34 D u) (hx : x ∈ D.X) (t : N.IsTensorLiouvilleMemPred2 D u x y) : ∃ e : CoreArithmeticNs3204 D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, IsMatrixLinearEventuallyPred26 D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] diff_on_diff_eq_lem_22 D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, matrix_linear_eq_lem_8308⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, matrix_linear_eq_lem_8308, fun w f h φ k => (((det_deriv_eq_lem_6 D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [matrix_linear_eq_lem_8308, one_pow, one_smul]⟩⟩
theorem post (d : CoreArithmeticNs3204 D) (a : N.MatrixLinearNs34 D u) (hx : x ∈ D.X) (t : N.IsTensorLiouvilleMemPred2 D u x d.y') : ∃ e : CoreArithmeticNs3204 D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (diff_on_diff_eq_lem_22 D u w f') := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -, -, polynomial_rings_exists_lem_690⟩ := mvpoly_poly_eq_lem (K := K) det_deriv_eq_lem_6 d a hx t
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938, -, -, combinatoricsGraphDef_634⟩ := (det_deriv_eq_lem_6 D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, -, -, -, matrix_linear_eq_lem_662⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.1 c (c2.trans polynomial_rings_eq_lem_3516)
  exact ⟨e, by rw [e1, c1, mvpoly_poly_eq_lem_1986]; rfl, e2, matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_12938.trans polynomial_rings_eq_lem_4406), fun w f f' h =>
    matrix_linear_eq_lem_662 w _ _ _ h ((combinatoricsGraphDef_634 w _ _).1 (polynomial_rings_exists_lem_690 w f' (artin_galois_prop_lem_1672 det_deriv_eq_lem_6 h) _ .rfl))⟩
include cn artinGaloisDef_132
theorem pre (d : CoreArithmeticNs3204 D) {a : CoreArithmeticNs1920 D.n ℚ} (r : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 a)) (hx : x ∈ D.X) (t : d.y = submoduleMatrixMatrixDef_2 a *ᵥ x) : ∃ e : CoreArithmeticNs3204 D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * coeff_deg_sum_mem_lem D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) f' := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := mvpoly_poly_eq_lem (K := K) det_deriv_eq_lem_6 d (core_arithmetic_iff_lem_1062 r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := (det_deriv_eq_lem_6 D K b).2.2.2.2.2.2.2.1 d (t.trans polynomial_rings_eq_lem_3516.symm)
  refine ⟨e, by rw [e1, mvpoly_poly_eq_lem_1986]; rfl, e2.trans polynomial_rings_eq_lem_4406, matrix_linear_eq_lem_9940, ?_, by rw [matrix_linear_eq_lem_8308, core_arithmetic_le_lem_4402, map_one, one_mul], fun w f f' h => core_arithmetic_eq_lem_18972 w _ _ _
    (val_fld_2500 w f (t ▸ ((det_deriv_eq_lem_6 D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (compact_eventually_lem (K := K) cn artinGaloisDef_132 r hy).symm)) h⟩
  rw [matrix_linear_eq_lem_662, polynomial_rings_exists_lem_690]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem det_eq_lem_342 {a : CoreArithmeticNs1920 D.n ℚ} (r : CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 a)) (s : d.σ = c.σ) (t : d.y = submoduleMatrixMatrixDef_2 a *ᵥ c.y) : N.MatrixLinearNs34 D (d.h * coeff_deg_sum_mem_lem D a * c.h⁻¹) ∧
    N.IsTensorLiouvilleMemPred2 D (d.h * coeff_deg_sum_mem_lem D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (idealIdealDef D (submoduleMatrixMatrixDef_2 a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] diff_on_diff_eq_lem_22 D (d.h * coeff_deg_sum_mem_lem D a * c.h⁻¹) w f' := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩ := pre (K := K) cn artinGaloisDef_132 det_deriv_eq_lem_6 d r c.ok.1 t
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792, core_arithmetic_le_lem_5312, core_arithmetic_le_lem_5848⟩ := (det_deriv_eq_lem_6 D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, -, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := (det_deriv_eq_lem_6 D K i).2.2.2.2.2.2.2.1 b (polynomial_rings_eq_lem_4406.trans core_arithmetic_le_lem_3670.symm)
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (det_deriv_eq_lem_6 D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, core_arithmetic_le_lem_4728, mvpoly_poly_eq_lem_1986, s]; exact c.σ.symm_trans_self)
  have core_arithmetic_le_lem_1400 := e.ok.2.2.1
  rw [matrix_linear_eq_lem_662, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_3792, mvpoly_poly_eq_lem_1986, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
  rw [e2, matrix_linear_eq_lem_9940, core_arithmetic_le_lem_2850, polynomial_rings_eq_lem_3516] at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  refine ⟨core_arithmetic_le_lem_1400, matrix_linear_le_lem_2040, fun w f f' φ l h h' => ?_⟩
  have := ((polynomial_rings_le_lem_1078 w φ f').1 (core_arithmetic_eq_lem_18972 w _ _ _ ((core_arithmetic_le_lem_5848 w _ _).1 h') (val_fld_2500 w f f' h))).2
  rwa [matrix_linear_eq_lem_8308, core_arithmetic_le_lem_4402, mvpoly_poly_eq_lem_1986, s, mul_pow, l, ← mul_pow, core_arithmetic_le_lem_5312, one_pow, one_smul] at this

include artinGaloisDef_260
theorem convex_measure_eq_lem_4656 (tensor_liouville_eq_lem : MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : IsPolynomialRingsEventuallyPred8) (el : IsAbsExistsPred82) (fx : ArtinGaloisStruct484) (schemes_curves_eq_zero_of_diff_on_diff_lem : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (polynomial_rings_eq_lem_4406 : IsCompactNormIffPred) (submoduleDef_184 : IsComplexAnalyticExistsPred34) (ar : IsTendstoEventuallyPred6) : IsComplexAnalyticEventuallyPred4 := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := submoduleDef_184 D K k r θ B p cm
  obtain ⟨ρ', n1, polynomial_rings_not_lem_24⟩ := exists_between n0
  obtain ⟨o', m', core_arithmetic_eq_lem_2118, cp, -⟩ := polynomial_rings_eq_lem_4406 D p cm.1 ρ'
  obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938⟩ := cp ρ polynomial_rings_not_lem_24
  have o := (polynomial_rings_eq_lem_4406 D p cm.1 ρ).1
  have coreArithmeticDef_2424 := (m' n1).1
  have mvpoly_poly_ideal_mem_lem_34 := c2.trans matrix_linear_eq_lem_12938
  obtain ⟨e, he, matrix_linear_eq_lem_13958, -, -⟩ := tensor_liouville_eq_lem D
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ {g}, PolynomialRingsNs2040 D g → CoreArithmeticNs1730 D (submoduleMatrixMatrixDef_2 g) := fun a => ((el D).2.1 _ a).2.1
  have abelianHeightsDef_526 : ∀ i, PolynomialRingsNs2058 D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.det_eq_lem_310 cn h) y.2).1
    rwa [show (artinGaloisDef_1108 ℝ γ).map ofReal = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have matrixLinearDef_666 : ∀ {w f g}, k ∣ w → PolynomialRingsNs2058 D w f → PolynomialRingsNs2040 D g → PolynomialRingsNs2058 D w (idealIdealDef D (submoduleMatrixMatrixDef_2 g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → PolynomialRingsNs2058 D w f → ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ matrixLinearDef_486 D p ρ, IsMatrixLinearEventuallyPred26 D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (b.2 ())
  have ty : ∀ q ∈ matrixLinearDef_486 D p ρ', Tendsto (fun σ => (d q σ).y') norm_sum_eq_lem_28 (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → (ℂ ≃+* ℂ) → CoreArithmeticNs1920 D.n ℂ, ∀ g q σ, (d (submoduleMatrixMatrixDef_2 g *ᵥ q) σ).h * coeff_deg_sum_mem_lem D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, PolynomialRingsNs2040 D g → ∀ q ∈ matrixLinearDef_486 D p ρ', submoduleMatrixMatrixDef_2 g *ᵥ q ∈ matrixLinearDef_486 D p ρ' → Tendsto (μ g q) norm_sum_eq_lem_28 (𝓝 (coeff_deg_sum_mem_lem D g)) ∧
      (∀ᶠ σ in norm_sum_eq_lem_28, N.MatrixLinearNs34 D (μ g q σ) ∧ N.IsTensorLiouvilleMemPred2 D (μ g q σ) (d q σ).y' (d (submoduleMatrixMatrixDef_2 g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → PolynomialRingsNs2058 D w f → ∀ᶠ σ in norm_sum_eq_lem_28,
        S σ w (idealIdealDef D (submoduleMatrixMatrixDef_2 g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] diff_on_diff_eq_lem_22 D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).1.and (T.sum_exists_of_lin_indep_lem _ (mvpoly_poly_ideal_mem_lem_34 m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (det_eq_lem_342 (K := K) cn artinGaloisDef_132 det_deriv_eq_lem_6 (mvpoly_poly_tot_deg_exists_lem_18 a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.sum_exists_of_lin_indep_lem _ (mvpoly_poly_ideal_mem_lem_34 m₁)).2.2.1.mul_const (coeff_deg_sum_mem_lem D g)).mul (MatrixLinearNs2740.tendsto_eq_lem_514 (T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => (A.and (((T.sum_exists_of_lin_indep_lem _ (mvpoly_poly_ideal_mem_lem_34 m₁)).2.2.2.1 w f linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).and
      ((T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).2.2.2.1 w _ linear_recurrence_eq_lem_486 (matrixLinearDef_666 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := linear_recurrence_eq_lem_486; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, PolynomialRingsNs2040 D g → submoduleMatrixMatrixDef_2 g *ᵥ p ∈ matrixLinearDef_486 D p ρ' → ∀ O ∈ 𝓝[D.X] (submoduleMatrixMatrixDef_2 g *ᵥ p), ∀ q ∈ matrixLinearDef_486 D p ρ', submoduleMatrixMatrixDef_2 g *ᵥ q ∈ matrixLinearDef_486 D p ρ' → ∀ᶠ σ in norm_sum_eq_lem_28,
      ∀ᶠ x in 𝓝[D.X] p, (N.IsTensorLiouvilleMemPred2 D (μ g q σ) x (matrix_linear_eq_lem_120 D (μ g q σ) x) ∧ matrix_linear_eq_lem_120 D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (idealIdealDef D (submoduleMatrixMatrixDef_2 g) k (θ · i)) x = diff_on_diff_eq_lem_22 D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have sum_le_lem_556 := ((cn D).2.1 _ (mvpoly_poly_tot_deg_exists_lem_18 a)).1
    have matrix_deriv_coeff_eq_lem : ∀ x, (submoduleMatrixMatrixDef_2 g)⁻¹ *ᵥ submoduleMatrixMatrixDef_2 g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (mvpoly_poly_tot_deg_exists_lem_18 a).1.1, one_mulVec]
    have matrix_linear_le_lem_84 := (polynomial_rings_eq_lem_4406 D _ (sum_le_lem_556.2 p cm.1) ρ').1
    have pc := (poly_prop_of_coeff_lem_4 D p cm.1).2.2.1 _ (sum_le_lem_556.2 p cm.1) ρ'
    rw [← core_arithmetic_eq_lem_2118 _ sum_le_lem_556] at matrix_linear_le_lem_84 pc
    have h_step_hyp_51372 : CoreArithmeticNs112 D (matrixLinearDef_486 D p ρ' ∩ (submoduleMatrixMatrixDef_2 g)⁻¹.mulVec '' matrixLinearDef_486 D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (matrix_linear_le_lem_84 x b.2).2⟩
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := t0 g a q m m₁
    filter_upwards [core_arithmetic_eq_lem_20322, eventually_all.2 fun i => wittMvpolyPolyDef_84 k _ dvd_rfl (abelianHeightsDef_526 i), eventually_all.2 fun i => hl dvd_rfl (abelianHeightsDef_526 i),
      eventually_all.2 fun i => hl dvd_rfl (matrixLinearDef_666 dvd_rfl (abelianHeightsDef_526 i) a), (ty q m).eventually (h_step_hyp_51372 q ⟨m, _, m₁, matrix_deriv_coeff_eq_lem q⟩).2,
      u1.eventually (core_arithmetic_eventually_of_compact_lem (K := K) cn artinGaloisDef_132 (mvpoly_poly_tot_deg_exists_lem_18 a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (submoduleMatrixMatrixDef_2 g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact sum_le_lem_556.2 x (matrix_linear_eq_lem_12938 b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show submoduleMatrixMatrixDef_2 g *ᵥ (submoduleMatrixMatrixDef_2 g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (mvpoly_poly_tot_deg_exists_lem_18 a).1.1, one_mulVec]; exact matrix_linear_eq_lem_12938 b)),
      u1.eventually ((artinGaloisDef_132 D K _ (core_arithmetic_iff_lem_1062 (mvpoly_poly_tot_deg_exists_lem_18 a)) p cm.1 _ (((cn D).2.1 _ (mvpoly_poly_tot_deg_exists_lem_18 a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 v6 h_step_hyp_39770
    filter_upwards [h_step_hyp_39770, (h_step_hyp_51372 p ⟨coreArithmeticDef_2424, _, mp, matrix_deriv_coeff_eq_lem p⟩).2] with x abelianHeightsDef_260 complexAnalyticDef_38
    refine ⟨abelianHeightsDef_260 v1.1, fun i => (schemes_curves_eq_zero_of_diff_on_diff_lem D _).2.2 _ _ h_step_hyp_51372 pc (fun y b => ⟨matrix_linear_le_lem_1238 i y (mvpoly_poly_ideal_mem_lem_34 b.1), ?_⟩) _ primeSpectrumIdealPrimeDef_4 (v2 i) complexAnalyticDef_38⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((artinGaloisDef_132 D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, PolynomialRingsNs2040 D g → ∀ q ∈ matrixLinearDef_486 D p ρ', submoduleMatrixMatrixDef_2 g *ᵥ q ∈ matrixLinearDef_486 D p ρ' → submoduleMatrixMatrixDef_2 g *ᵥ p ∈ matrixLinearDef_486 D p ρ' → ∀ᶠ σ in norm_sum_eq_lem_28,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := (T.sum_exists_of_lin_indep_lem _ (mvpoly_poly_ideal_mem_lem_34 mp)).2.2.2.2
    filter_upwards [polynomial_rings_le_lem_1078, t1 g a mp O matrix_linear_le_lem_2040 q m m₁, t1 g a mp O matrix_linear_le_lem_2040 p coreArithmeticDef_2424 mp, (t0 g a q m m₁).2.1, (t0 g a p coreArithmeticDef_2424 mp).2.1] with σ v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4
    have := ((matrix_linear_eq_lem_10350 D e he).2.2.2 p cm.1).2 _ (core_arithmetic_eq_lem_12912 (det_eq_lem_222 primeSpectrumIdealPrimeDef_4.1) matrix_linear_le_lem_1238.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x abelianHeightsDef_260 complexAnalyticDef_38 hx
      have mvpolyPolyDef_950 := pow_ne_zero k ((cn D).1 _ matrix_linear_le_lem_1238.1 x hx _ abelianHeightsDef_260.1.1).1
      have core_arithmetic_eq_lem_9840 := pow_ne_zero k ((cn D).1 _ primeSpectrumIdealPrimeDef_4.1 x hx _ complexAnalyticDef_38.1.1).1
      refine (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx matrix_linear_le_lem_1238.1 (det_eq_lem_222 primeSpectrumIdealPrimeDef_4.1) abelianHeightsDef_260.1.1).1 ?_
      rw [v1 _ abelianHeightsDef_260.1.2 _ complexAnalyticDef_38.1.2 ⟨_, div_ne_zero core_arithmetic_eq_lem_9840 mvpolyPolyDef_950, funext fun i => ((div_eq_iff core_arithmetic_eq_lem_9840).1 ((complexAnalyticDef_38.2 i).symm.trans (abelianHeightsDef_260.2 i))).trans (by
        rw [diff_on_diff_eq_lem_22, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact artin_galois_exists_lem_722 artinGaloisDef_260 hx primeSpectrumIdealPrimeDef_4.1 complexAnalyticDef_38.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) primeSpectrumIdealPrimeDef_4.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := ar D e _ norm_sum_eq_lem_28 (fun q σ => (d q σ).h) p he cm _ (o' p coreArithmeticDef_2424).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).2.2.1, by
      filter_upwards [(T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (matrix_linear_eq_lem_10350 D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (matrix_linear_eq_lem_13958 i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at wittMvpolyPolyDef_84
  have matrix_linear_le_lem_2088 : ∀ q ∈ matrixLinearDef_486 D p ρ', D.CombinatoricsGraphNs366 q → ∀ᶠ σ in norm_sum_eq_lem_28, N.IsTensorLiouvilleMemPred2 D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p coreArithmeticDef_2424).2)).eventually_nhds
    obtain ⟨t, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := (((((core_arithmetic_eq_of_cont_lem_30 (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← matrix_linear_eq_zero_lem_1314] at matrix_linear_lt_lem_352
    obtain ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one matrix_linear_eq_lem_12402.1 matrix_linear_eq_lem_12402.2).ne' this
    obtain ⟨_, ⟨d1, combinatorics_graph_eq_lem_3330⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((polynomial_rings_le_lem_1078 O matrix_linear_le_lem_2040).and matrix_linear_lt_lem_352)
    obtain ⟨z, -, -, hz⟩ := d1 (mvpoly_poly_tot_deg_exists_lem_18 d2).1
    replace combinatorics_graph_eq_lem_3330 := combinatorics_graph_eq_lem_3330 ((mvpoly_poly_tot_deg_exists_lem_18 d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84 δ d2 (o' _ combinatorics_graph_eq_lem_3330).2, t2 δ d2 q m (d3.symm ▸ m) combinatorics_graph_eq_lem_3330, k, ((MatrixLinearNs2740.tendsto_eq_lem_514 u1).prodMk (ty q m)).eventually
      ((artinGaloisDef_132 D K 1 ⟨by simp, by simp⟩ q c.1 q (poly_eq_of_mvpoly_lem_166 c.1)).2.1 O matrix_linear_le_lem_2040)] with σ v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := primeSpectrumIdealPrimeDef_4 (det_eq_lem_222 v1.1)
    have complexAnalyticDef_128 := artin_galois_exists_lem_722 artinGaloisDef_260 (d q σ).ok.2.1 (det_eq_lem_222 v1.1) abelianHeightsDef_260
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at complexAnalyticDef_128
    have complexAnalyticDef_66 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 abelianHeightsDef_260.1 (core_arithmetic_iff_lem_1062 (mvpoly_poly_tot_deg_exists_lem_18 d2)) v1.1 (((cn D).2.1 _ (mvpoly_poly_tot_deg_exists_lem_18 d2)).2 _ abelianHeightsDef_260.1)).2 (core_arithmetic_eq_lem_4016 he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) abelianHeightsDef_260.1 ((core_arithmetic_eq_lem_9512 artinGaloisDef_260 abelianHeightsDef_260.1 v1.1 matrix_linear_le_lem_1238.1 complexAnalyticDef_128).1 matrix_linear_le_lem_1238.2))
    have h_le_hyp_11112 := (artinGaloisDef_132 D K _ (det_eq_lem_222 v1.1) _ (d q σ).ok.2.1 _ (artin_galois_exists_lem_722 artinGaloisDef_260 ((mvpoly_poly_tot_deg_exists_lem_18 d2).2 _ abelianHeightsDef_260.1) v1.1 complexAnalyticDef_66)).1
    rwa [(hz _ complexAnalyticDef_38 h_le_hyp_11112.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 matrix_linear_le_lem_2040) d3).symm] at complexAnalyticDef_128
  have matrixLinearDef_96 : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ matrixLinearDef_486 D p ρ', N.IsTensorLiouvilleMemPred2 D (u σ) x (matrix_linear_eq_lem_120 D (u σ) x) ∧ matrix_linear_eq_lem_120 D (u σ) x ∈ matrixLinearDef_486 D p ρ := by
    have := core_arithmetic_eventually_of_compact_lem (K := K) (g := 1) cn artinGaloisDef_132 ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (matrix_linear_eq_lem_12938 b).1) o fun x b => (one_mulVec x).symm ▸ matrix_linear_eq_lem_12938 b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and core_arithmetic_eq_lem_20322).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have matrix_linear_lt_lem_352 : ∀ g, PolynomialRingsNs2040 D g → submoduleMatrixMatrixDef_2 g *ᵥ p ∈ matrixLinearDef_486 D p ρ' → ∀ w f, k ∣ w → PolynomialRingsNs2058 D w f → ∀ᶠ σ in norm_sum_eq_lem_28, ∀ c : CoreArithmeticNs3204 D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (diff_on_diff_eq_lem_22 D (u σ) w f')) →
      K.J c w (idealIdealDef D (submoduleMatrixMatrixDef_2 g) w f) (idealIdealDef D (submoduleMatrixMatrixDef_2 g) w (diff_on_diff_eq_lem_22 D (u σ) w (S σ w f))) := fun g a m w f linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 => by
    filter_upwards [core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84 g a (o' _ m).2, matrixLinearDef_96, matrix_linear_le_lem_2088 p coreArithmeticDef_2424 cm, (t0 g a p coreArithmeticDef_2424 m).2.1, (t0 g a p coreArithmeticDef_2424 m).2.2 w f linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500,
      (T.sum_exists_of_lin_indep_lem p (mvpoly_poly_ideal_mem_lem_34 coreArithmeticDef_2424)).2.2.2.1 w _ linear_recurrence_eq_lem_486 (matrixLinearDef_666 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 a)] with σ v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4 v6 h_step_hyp_39770 c c1 c2
    rw [cont_eq_zero_lem det_deriv_eq_lem_6 (c2 _ _ _ h_step_hyp_39770), c1]
    filter_upwards [mvpoly_poly_coeff_le_lem_158 (K := K) artinGaloisDef_132 v1.1 cm.1 matrix_linear_le_lem_1238 (v6.and (mvpoly_poly_coeff_le_lem_158 (K := K) artinGaloisDef_132 primeSpectrumIdealPrimeDef_4.1 matrix_linear_le_lem_1238.1 primeSpectrumIdealPrimeDef_4.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (mvpoly_poly_tot_deg_exists_lem_18 a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x abelianHeightsDef_260 complexAnalyticDef_38 hx
    have := ((matrix_linear_eq_lem_10350 D e he).2.2.2 x hx).1 _ _ v2
    rw [← compact_eventually_lem (K := K) cn artinGaloisDef_132 (mvpoly_poly_tot_deg_exists_lem_18 a) hx, core_arithmetic_eq_lem_14034 (K := K) cn artinGaloisDef_260 artinGaloisDef_132 hx (core_arithmetic_iff_lem_1062 (mvpoly_poly_tot_deg_exists_lem_18 a)) v1.1 (((cn D).2.1 _ (mvpoly_poly_tot_deg_exists_lem_18 a)).2 x hx) (v3 _ complexAnalyticDef_38).1, diff_on_diff_eq_lem_22,
      abelianHeightsDef_260.2.1, ← diff_on_diff_eq_lem_22, core_arithmetic_eq_lem_14034 (K := K) cn artinGaloisDef_260 artinGaloisDef_132 hx v1.1 primeSpectrumIdealPrimeDef_4.1 abelianHeightsDef_260.1 abelianHeightsDef_260.2.2.1, diff_on_diff_eq_lem_22, diff_on_diff_eq_lem_22, this.1, this.2]
    rfl
  refine ⟨_, (o' p coreArithmeticDef_2424).2, fun ι _ j f 𝒢 hf fg hg Q artin_galois_le_lem_2710 matrixMatrixDef_222 hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ matrixLinearDef_486 D p ρ' ∧ D.CombinatoricsGraphNs366 q := Set.forall_mem_insert.2 ⟨⟨coreArithmeticDef_2424, cm⟩, fun q b => ⟨artin_galois_le_lem_2710 b, hq q b⟩⟩
  filter_upwards [core_arithmetic_eq_lem_20322, matrixLinearDef_96, T.all ι j f hf, (eventually_all_finite (matrixMatrixDef_222.insert p)).2 fun q b => ((matrix_linear_le_lem_2088 q (iq q b).1 (iq q b).2).and
      (T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 (iq q b).1)).1).and ((eventually_all.2 fun i => (T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 (iq q b).1)).2.2.2.1 k _ dvd_rfl (abelianHeightsDef_526 i)).and
        (eventually_all.2 fun i => (T.sum_exists_of_lin_indep_lem q (mvpoly_poly_ideal_mem_lem_34 (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => matrix_linear_lt_lem_352 g (hg g b).1 (hg g b).2 k _ dvd_rfl (abelianHeightsDef_526 i)).and
      (eventually_all.2 fun i => matrix_linear_lt_lem_352 g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 matrix_linear_le_lem_1238 primeSpectrumIdealPrimeDef_4
  refine ⟨fun y i => diff_on_diff_eq_lem_22 D (u σ) k (S σ k (θ · i)) y, fun i => diff_on_diff_eq_lem_22 D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -⟩, complexAnalyticDef_66, h_le_hyp_11112⟩ := matrix_linear_le_lem_1238 x b
    obtain ⟨c, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := post (K := K) det_deriv_eq_lem_6 (d x σ) v1.1 hx.1 abelianHeightsDef_260
    refine ⟨c, ⟨linear_recurrence_eq_lem_486.trans complexAnalyticDef_38, linear_recurrence_eq_lem_320, fun i => linear_recurrence_eq_lem_844 _ _ _ (complexAnalyticDef_66 i)⟩, fun _ => linear_recurrence_eq_lem_500.trans complexAnalyticDef_128, fun i => linear_recurrence_eq_lem_844 _ _ _ (h_le_hyp_11112 i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (primeSpectrumIdealPrimeDef_4 g a).1 i c linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844, fun i => (primeSpectrumIdealPrimeDef_4 g a).2 i c linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, polynomial_rings_le_lem_1128⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := post (K := K) det_deriv_eq_lem_6 a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, matrix_linear_eq_lem_12938, fun i => combinatoricsGraphDef_634 _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => combinatoricsGraphDef_634 _ _ _ (polynomial_rings_le_lem_1128 i),
      fun z => absurd (.inl z) b⟩

end PureShimura.MatrixLinearNs826.CoreArithmeticNs2178
