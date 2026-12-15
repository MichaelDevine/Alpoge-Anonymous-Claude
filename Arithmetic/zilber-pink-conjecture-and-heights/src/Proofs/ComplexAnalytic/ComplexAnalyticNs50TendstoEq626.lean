import Proofs.PolynomialRings.PolynomialRingsNs1812CoreArithmeticLt
import Proofs.MatrixLinear.MatrixLinearNs1220CoreArithmeticLe
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsMvpoly

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.MatrixLinearNs826.ComplexAnalyticNs50
open Matrix Complex Filter Topology Set PolynomialRingsNs1812
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 CoreArithmeticNs3660)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MvPolynomial (eval)
variable {D : PolynomialRingsNs280} {K : CoreArithmeticNs812 D} {k r j : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {f : IsMatrixDetPrimeExistsPred2 D} {p q : IsPolynomialRingsEqPred490 D.n ℝ} {O U : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
  {ι : Type} {𝓕 : Filter ι} {F : ι → IsMatrixDetPrimeExistsPred2 D}

theorem tendsto_eq_lem_626 (z : ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => σ z) norm_sum_eq_lem_28 (𝓝 z) := by
  exact tendsto_inf_right (tendsto_iInf' z tendsto_comap)
theorem poly_tendsto_coeff_le_lem (M : CoreArithmeticNs1920 r ℂ) : Tendsto (fun σ : ℂ ≃+* ℂ => M.map σ) norm_sum_eq_lem_28 (𝓝 M) := by
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_eq_lem_626 _
theorem IsCoreArithmeticEqPred2272 {q : Polynomial ℂ} (m : q.Monic) {z : ℂ} (h : q.IsRoot z) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ i < q.natDegree, ‖q.coeff i‖ ≤ C) :
    ‖z‖ ≤ C + 1 := by
  lift C to NNReal using c0
  have := h.norm_lt_cauchyBound m.ne_zero
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  exact_mod_cast this.le.trans (add_le_add (Finset.sup_le (a := C) fun i k => b i (Finset.mem_range.1 k)) le_rfl)
theorem idealSubmoduleDef (h : TendstoUniformlyOn F f 𝓕 O) (o : O ∈ 𝓝[D.X] q) (c : ContinuousWithinAt f D.X q) {κ : Type} {𝓖 : Filter κ}
    {a : κ → ι} {x : κ → IsPolynomialRingsEqPred490 D.n ℝ} (ha : Tendsto a 𝓖 𝓕) (hx : Tendsto x 𝓖 (𝓝[D.X] q)) :
    Tendsto (fun t => F (a t) (x t)) 𝓖 (𝓝 (f q)) := by
  exact TendstoUniformlyOn.tendsto_comp (F := fun t => F (a t)) (s := O ∩ D.X)
    (fun u hu => ha.eventually (h.mono inter_subset_left u hu)) (c.mono inter_subset_right)
    ((nhdsWithin_inter_of_mem o).symm ▸ hx)
theorem complex_analytic_eq_lem_304 {v} (core_arithmetic_eq_lem_15176 : v ∈ K.Ω) (h : IsMatrixLinearEventuallyPred26 D f (K.pt v)) : AnalyticAt ℂ (fun v => f (K.pt v)) v := by
  have := (Ab.complex_analytic_iff_lem_56 K.toComplexAnalyticNs30 (K.bij.1 v core_arithmetic_eq_lem_15176).1).1 h
  rwa [(K.bij.1 v core_arithmetic_eq_lem_15176).2] at this
theorem polynomial_rings_eq_lem_7176 (witt_subspace_prop_lem_328 : IsAnalyticTendstoNormEventuallyPred) (K : CoreArithmeticNs812 D) (o : CoreArithmeticNs112 D U) (u : IsPreconnected U) (h : ∀ x ∈ U, IsMatrixLinearEventuallyPred26 D f x) {C : ℝ}
    (b : ∀ᶠ i in 𝓕, ∀ x ∈ U, IsMatrixLinearEventuallyPred26 D (F i) x ∧ ‖F i x‖ ≤ C) (hp : p ∈ U) (m : O ∈ 𝓝[D.X] p) (t : TendstoUniformlyOn F f 𝓕 O)
    (hq : q ∈ U) {x : ι → IsPolynomialRingsEqPred490 D.n ℝ} (hx : Tendsto x 𝓕 (𝓝[D.X] q)) : Tendsto (fun i => F i (x i)) 𝓕 (𝓝 (f q)) := by
  have e : K.cd '' U = K.Ω ∩ K.pt ⁻¹' U := Subset.antisymm (image_subset_iff.2 fun y a => ⟨(K.bij.2 y (o y a).1).1,
    show K.pt _ ∈ U by rwa [(K.bij.2 y (o y a).1).2.1]⟩) fun v a => ⟨_, a.2, (K.bij.1 v a.1).2⟩
  have op : IsOpen (K.cd '' U) := isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun y a => e.symm ▸ inter_mem
    (K.op.1.mem_nhds (K.bij.2 y (o y a).1).1) (Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 (o y a).1 (o y a).2))
  have matrix_linear_eq_lem_6810 : ∀ g : IsMatrixDetPrimeExistsPred2 D, (∀ x ∈ U, IsMatrixLinearEventuallyPred26 D g x) → AnalyticOnNhd ℂ (fun v => g (K.pt v)) (K.cd '' U) := fun g a v m =>
    complex_analytic_eq_lem_304 (e.le m).1 (a _ (e.le m).2)
  have := (witt_subspace_prop_lem_328 _ _ 𝓕 _ (fun i v => F i (K.pt v)) _ C op (u.image _ (K.matrix_linear_eq_lem_6810.2.mono fun y a => (o y a).1)) (matrix_linear_eq_lem_6810 f h)
    (b.mono fun i a => ⟨matrix_linear_eq_lem_6810 _ fun y m => (a y m).1, fun v m => (a _ (e.le m).2).2⟩) _ ⟨p, hp, rfl⟩ _
    (Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 (o p hp).1 m) (t.comp _)).tendsto_comp (matrix_linear_eq_lem_6810 f h _ ⟨q, hq, rfl⟩).continuousAt.continuousWithinAt ⟨q, hq, rfl⟩
    (g := fun i => K.cd (x i)) (op.nhdsWithin_eq ⟨q, hq, rfl⟩ ▸ (K.matrix_linear_eq_lem_6810.2 q (o q hq).1).tendsto.comp hx)
  rw [(K.bij.2 q (o q hq).1).2.1] at this
  exact this.congr' ((hx.eventually self_mem_nhdsWithin).mono fun i a => congrArg _ (K.bij.2 _ a).2.1)
theorem IsNormLePred22 (h : ∀ x ∈ D.X, IsMatrixLinearEventuallyPred26 D f x) (b : ∀ᶠ i in 𝓕, ∀ x ∈ O, IsMatrixLinearEventuallyPred26 D (F i) x) (t : TendstoUniformlyOn F f 𝓕 O) :
    ConvexMeasureNs1758 𝓕 (Metric.ball 1 1 ×ˢ (K.Ω ∩ K.pt ⁻¹' O)) (fun i => K.hat 1 (F i)) (K.hat 1 f) := by
  have matrix_linear_eq_lem_6810 : ∀ (g : IsMatrixDetPrimeExistsPred2 D) (a : ℂ × _), a.2 ∈ K.Ω → IsMatrixLinearEventuallyPred26 D g (K.pt a.2) → AnalyticAt ℂ (K.hat 1 g) a := fun g a m o =>
    (analyticAt_fst.pow 1).mul ((complex_analytic_eq_lem_304 m o).comp analyticAt_snd)
  refine ⟨fun a m => matrix_linear_eq_lem_6810 _ a m.2.1 (h _ (K.bij.1 _ m.2.1).1), b.mono fun i e a m => matrix_linear_eq_lem_6810 _ a m.2.1 (e _ m.2.2),
    Metric.tendstoUniformlyOn_iff.2 fun ε e => (Metric.tendstoUniformlyOn_iff.1 t _ (half_pos e)).mono fun i s a m => ?_⟩
  have a1 := norm_lt_of_mem_ball m.1
  have a2 := s _ m.2.2
  rw [dist_eq_norm] at a2
  rw [norm_one] at a1
  rw [dist_eq_norm, CoreArithmeticNs812.hat, CoreArithmeticNs812.hat, ← mul_sub, norm_mul, pow_one]
  exact (mul_lt_mul'' a1 a2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
theorem complex_analytic_prop_lem_28 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {O : Set E} {Φ' : ι → E → Fin r → ℂ} {Φ : E → Fin r → ℂ}
    (h : ∀ a, ConvexMeasureNs1758 𝓕 O (fun i x => Φ' i x a) fun x => Φ x a) : ConvexMeasureNs1758 𝓕 O Φ' Φ := by
  exact ⟨fun x m => analyticAt_pi_iff.2 fun a => (h a).1 x m, (eventually_all.2 fun a => (h a).2.1).mono fun i e x m =>
    analyticAt_pi_iff.2 fun a => e a x m, Metric.tendstoUniformlyOn_iff.2 fun ε e => (eventually_all.2 fun a =>
      Metric.tendstoUniformlyOn_iff.1 (h a).2.2 ε e).mono fun i s x m => (dist_pi_lt_iff e).2 fun a => s a x m⟩
def ArtinGaloisNs2082 (c : (ℂ ≃+* ℂ) → CoreArithmeticNs3204 D) (q : IsPolynomialRingsEqPred490 D.n ℝ) : Prop :=
  (∀ᶠ σ in norm_sum_eq_lem_28, (c σ).σ = σ ∧ (c σ).y = q ∧ (c σ).y' = q ∧ (c σ).s = 1) ∧ Tendsto (fun σ => (c σ).h) norm_sum_eq_lem_28 (𝓝 1)

variable (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (det_deriv_eq_lem_6 : IsBijIffPred) (it : IsDiffAnalyticSubmoduleNeZeroPred) (rk : IsMvpolyPolyExistsPred36) (poly_prop_of_coeff_lem_4 : IsMatrixLinearExistsPred546) (polynomial_rings_eq_lem_4406 : IsCompactNormIffPred) (B : ComplexAnalyticNs18 3 k θ)
include det_deriv_eq_lem_6
theorem sum_ne_zero_of_abs_lem (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (K : CoreArithmeticNs812 D) (hp : p ∈ D.X) (a : ∀ i, IsAlgebraic ℚ (p i)) (hq : q ∈ D.X) : ∃ c, ArtinGaloisNs2082 c q := by
  obtain ⟨t, t', -⟩ := ((ch D).1 p hp).2 q hq
  replace t := (artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 p hp).2.1 _ t)
  have c : ∀ σ : ℂ ≃+* ℂ, (∀ z, IsAlgebraic ℚ z → σ z = z) → ∃ c : CoreArithmeticNs3204 D, c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.h = 1 := fun σ h =>
    ⟨⟨σ, p, p, 1, 1, hp, hp, ⟨by simp, by simp⟩, one_ne_zero, by
      have i := h I ⟨.X ^ 2 + 1, (Polynomial.monic_X_pow_add (by simp)).ne_zero, by simp⟩
      have y : ∀ l, σ (p l) = p l := fun l => h _ (a l).algebraMap
      rw [show (D.mvpoly_poly_coeff_ne_zero_lem p).map σ = D.mvpoly_poly_coeff_ne_zero_lem p from Matrix.ext fun _ _ => by
        simp [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, ad, mvpoly_poly_eq_lem_10, sq, mul_apply, Matrix.sum_apply, i, y, map_ofNat], mul_one, one_mul, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 hp]⟩,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, -⟩ := (det_deriv_eq_lem_6 D K (c (.refl ℂ) fun _ _ => rfl).choose).2.2.2.2.2.2.2.2.2 _ t p hp q t'
  obtain ⟨l, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, -⟩ := (det_deriv_eq_lem_6 D K m).2.2.2.2.2.2.1
  have : Nonempty (CoreArithmeticNs3204 D) := ⟨m⟩
  choose! e he using fun (σ : ℂ ≃+* ℂ) (h : ∀ z, IsAlgebraic ℚ z → σ z = z) => show ∃ e : CoreArithmeticNs3204 D,
      (e.σ = σ ∧ e.y = q ∧ e.y' = q ∧ e.s = 1) ∧ m.h * m.h⁻¹.map σ = e.h by
    obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := c σ h
    obtain ⟨d, d1, d2, d3, core_arithmetic_le_lem_3474, -⟩ := (det_deriv_eq_lem_6 D K l).2.2.2.2.2.2.2.1 c (by rw [c2, core_arithmetic_le_lem_1308, log_sum_prod_exists_lem])
    obtain ⟨a, a1, a2, a3, polynomial_rings_le_lem_1128, -⟩ := (det_deriv_eq_lem_6 D K d).2.2.2.2.2.2.2.1 m (by rw [log_sum_prod_exists_lem, d3, matrix_linear_eq_lem_12938])
    obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, -⟩ := (det_deriv_eq_lem_6 D K a).2.2.2.2.2.1 _ (inv_ne_zero a.ok.2.2.2.1)
    exact ⟨e, ⟨by rw [e1, a1, d1, l1, m1, c1]; rfl, by rw [e2, a2, d2, sqrtNormIntegralDef, abelian_heights_eq_lem_2914], by rw [matrix_linear_eq_lem_9940, a3, abelian_heights_eq_lem_2914],
      matrix_linear_eq_lem_8308.trans (mul_inv_cancel₀ a.ok.2.2.2.1)⟩, by rw [matrix_linear_eq_lem_662, polynomial_rings_le_lem_1128, core_arithmetic_le_lem_3474, core_arithmetic_le_lem_2090, combinatoricsGraphDef_634, c1, m1, one_mul]; rfl⟩
  have g : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ z, IsAlgebraic ℚ z → σ z = z := mem_inf_of_left (mem_principal_self _)
  exact ⟨e, g.mono fun σ h => (he σ h).1, mul_nonsing_inv _ m.ok.2.2.1.1 ▸
    ((poly_tendsto_coeff_le_lem _).const_mul m.h).congr' (g.mono fun σ h => (he σ h).2)⟩
include B
include rk in
theorem core_arithmetic_lt_lem_330 (h : PolynomialRingsNs2058 D (k * j) f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x d θ' f', ArtinGaloisNs1958 K k θ θ' σ x d → K.J d (k * j) f f' →
    ‖f' x‖ ≤ C * ‖θ' x‖ ^ j := by
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, mvpolyPolyDef_182, e⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) _ mvpoly_poly_coeff_le_lem_62
  replace e := fun s x hx => ((e s x hx).2 ()).1
  replace mvpolyPolyDef_182 := mvpolyPolyDef_182 ()
  generalize R () = R at e mvpolyPolyDef_182
  refine ⟨∑ i ∈ Finset.range R.natDegree, ∑ m ∈ (R.coeff i).support, ‖(R.coeff i).coeff m‖ + 1 + 1, by positivity,
    ((tendsto_finsetSum (Finset.range R.natDegree) fun i _ => tendsto_finsetSum (R.coeff i).support fun m _ =>
      (tendsto_eq_lem_626 ((R.coeff i).coeff m)).norm).eventually_le_const (lt_add_one _)).mono ?_⟩
  rintro _ le _ d θ' f' ⟨rfl, rfl, u⟩ v
  obtain ⟨_, b, -⟩ := B.1
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  have a := fun i => ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ (u i)).2.2.1
  have n : 0 < ‖θ' d.y'‖ := norm_pos_iff.2 fun z => b.model.ne _ d.ok.1 (funext fun i => (map_eq_zero d.σ).1
    ((a i).trans (mul_eq_zero_of_right _ (congrFun z i))))
  obtain ⟨t, ht⟩ := d.σ.surjective ((‖θ' d.y'‖⁻¹ : ℝ) / d.s ^ k)
  have := IsCoreArithmeticEqPred2272 ((mvpolyPolyDef_182.map _).map (d.σ : ℂ →+* ℂ)) (Polynomial.IsRoot.map (e t _ d.ok.1)) (le_trans (by positivity) le) fun i hi => by
    rw [(mvpolyPolyDef_182.map _).natDegree_map, mvpolyPolyDef_182.natDegree_map] at hi
    rw [Polynomial.coeff_map, Polynomial.coeff_map, MvPolynomial.eval_eq, map_sum]
    refine ((norm_sum_le_of_le _ fun m _ => ?_).trans (Finset.single_le_sum (f := fun i => ∑ m ∈ (R.coeff i).support,
      ‖d.σ ((R.coeff i).coeff m)‖) (fun _ _ => by positivity) (Finset.mem_range.2 hi))).trans le
    rw [map_mul, norm_mul, map_prod, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_)
    rw [map_pow, norm_pow, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, ht, a, ← mul_assoc, div_mul_cancel₀ _ s0,
      norm_mul, Complex.norm_real, norm_inv, norm_norm]
    exact pow_le_one₀ (by positivity) ((inv_mul_le_one₀ n).2 (norm_le_pi_norm _ l))
  rwa [map_mul, map_pow, RingHom.coe_coe, ht, ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ v).2.2.1, pow_mul, ← mul_assoc, ← mul_pow,
    div_mul_cancel₀ _ s0, norm_mul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow,
    inv_mul_le_iff₀' (pow_pos n j)] at this
include it
theorem matrixDef (measurableDef_2 : IsPolyEqPred8) (mt : MvpolyPolyFinrankStruct22) (hq : q ∈ D.X) (o : O ∈ 𝓝[D.X] q) {φ ψ : (ℂ ≃+* ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ}
    (t : ∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) norm_sum_eq_lem_28 O ∧ TendstoUniformlyOn (fun σ x => ψ σ x i) (θ · i) norm_sum_eq_lem_28 O)
    (g : ∀ᶠ σ in norm_sum_eq_lem_28, ConvexMeasureSitesNs2 K k θ (φ σ) O σ ∧ ConvexMeasureSitesNs2 K k θ (ψ σ) O σ) :
    (∃ x, Tendsto x norm_sum_eq_lem_28 (𝓝[D.X] q) ∧ ∀ᶠ σ in norm_sum_eq_lem_28, ConvexMeasureNs1122 (φ σ (x σ)) (ψ σ q)) ∧
      ∃ O' ∈ 𝓝[D.X] q, ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ O', ∀ x' ∈ O', ConvexMeasureNs1122 (φ σ x) (φ σ x') → x = x' := by
  obtain ⟨I, inj, e⟩ := measurableDef_2 D K k r θ B q hq
  have h := fun i => (it D _).1.1 (B.2.2.1 i).1.1
  have c1 := fun i => IsNormLePred22 (K := K) (h i) (g.mono fun σ a => a.1.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i) (t i).1
  have c2 := fun i => IsNormLePred22 (K := K) (h i) (g.mono fun σ a => a.2.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i) (t i).2
  have pc := fun x m => (K.bij.2 x m).2.1
  have prod_eq_of_matrix_sum_lem := (K.matrix_linear_eq_lem_6810.2 q hq).tendsto
  obtain ⟨⟨O', o', mvpolyPolyAbsDef_78⟩, m⟩ := mt _ _ _ norm_sum_eq_lem_28 _ _ (prod_mem_nhds (Metric.ball_mem_nhds 1 one_pos) (inter_mem (K.op.1.mem_nhds
    (K.bij.2 q hq).1) (Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 hq o))) _ _ (by simp [add_comm]) inj (complex_analytic_prop_lem_28 fun a => c1 (I a))
  obtain ⟨x, x1, -, core_arithmetic_le_lem_5742⟩ := m _ (complex_analytic_prop_lem_28 fun a => c2 (I a))
  refine ⟨⟨_, (Ab.tendsto_eq_lem_348 K.toComplexAnalyticNs30 hq).comp x1.snd_nhds, ((x1.fst_nhds.eventually_ne one_ne_zero).and (eventually_all.2 fun i =>
    show ∀ᶠ σ in norm_sum_eq_lem_28, K.hat 1 (φ σ · i) (x σ) = K.hat 1 (ψ σ · i) (1, K.cd q) from ?_)).mono fun σ a =>
      ⟨_, a.1, funext fun i => by simpa [CoreArithmeticNs812.hat, pc q hq] using (a.2 i).symm⟩⟩, ?_⟩
  · obtain ⟨j, P, p1, p2, y, hy, core_arithmetic_ne_zero_lem_70⟩ := e i
    have w : ∀ (χ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) a, (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l => K.hat 1 (χ · (I l)) a) =
        a.1 ^ 1 • fun b => χ (K.pt a.2) (b.elim i I) := fun χ a => funext fun b => by cases b <;> rfl
    have z : ∀ σ χ a, ConvexMeasureSitesNs2 K k θ χ O σ → K.pt a.2 ∈ O → eval (fun b : Option _ => b.elim (K.hat 1 (χ · i) a) fun l =>
        K.hat 1 (χ · (I l)) a) (P.map (σ : ℂ →+* ℂ)) = 0 := fun σ χ a u m => by
      obtain ⟨d, rfl, v, v'⟩ := u _ m
      have := ((det_deriv_eq_lem_6 D K d).2.2.2.1 _ _ _ ((det_deriv_eq_lem_6 D K d).2.2.2.2.1 _ _ _ (fun y b => θ y (b.elim i I)) (fun y b => χ y (b.elim i I)) P
        (fun b => v' _) p1)).2.2.1
      simp only [p2 _ d.ok.1, map_zero, v] at this
      rw [w, OptimalSubvarieties.MatrixLinearNs1428.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (p1.map _), (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ d.ok.2.2.2.1), mul_zero]
    refine core_arithmetic_le_lem_5742 _ _ _ P (fun σ => P.map (σ : ℂ →+* ℂ)) (c1 i) (c2 i) (fun σ => MvPolynomial.support_map_subset _ _)
      (fun m => by simp only [MvPolynomial.coeff_map]; exact tendsto_eq_lem_626 _)
      (g.mono fun σ a b m => ⟨z σ _ b a.1 m.2.2, z σ _ b a.2 m.2.2⟩) fun n => core_arithmetic_ne_zero_lem_70 ?_
    generalize MvPolynomial.pderiv none P = Q at n
    have mm : (fun y => eval (fun b => θ y (b.elim i I)) Q) ∈ CoreArithmeticNs3660 D := by
      clear n
      induction Q using MvPolynomial.induction_on with
      | C a => simp only [MvPolynomial.eval_C]; exact (CoreArithmeticNs3660 D).algebraMap_mem a
      | add a b u v => simp only [map_add]; exact add_mem u v
      | mul_X a b u => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem u (B.2.2.1 (b.elim i I)).1
    exact (it D _).2.2 0 _ polynomial_rings_ne_zero_lem_456 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 mm.1 x m, 0, analyticAt_const,
      .of_forall fun _ => rfl⟩) q hq ((((tendsto_const_nhds.prodMk_nhds prod_eq_of_matrix_sum_lem).eventually n).and self_mem_nhdsWithin).mono
        fun x a => by simpa [w, pc x a.2] using a.1) hy
  obtain ⟨_, b, -⟩ := B.1
  obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hq)
  have s1 : Tendsto (fun a => a.2.1) (norm_sum_eq_lem_28 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_fst.comp tendsto_snd
  have s2 : Tendsto (fun a => a.2.2) (norm_sum_eq_lem_28 ×ˢ 𝓝[D.X] q ×ˢ 𝓝[D.X] q) _ := tendsto_snd.comp tendsto_snd
  have mvpolyPolyDef_950 := idealSubmoduleDef (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s1
  have core_arithmetic_eq_lem_9840 := (idealSubmoduleDef (t i).1 o ((it D _).2.1 q hq (h i q hq)).1 tendsto_fst s2).div mvpolyPolyDef_950 n
  rw [div_self n] at core_arithmetic_eq_lem_9840
  obtain ⟨_, u1, _, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := eventually_prod_iff.1 ((mvpolyPolyDef_950.eventually_ne n).and (((core_arithmetic_eq_lem_9840.prodMk_nhds (prod_eq_of_matrix_sum_lem.comp s1)).eventually o').and
    ((tendsto_const_nhds.prodMk_nhds (prod_eq_of_matrix_sum_lem.comp s2)).eventually o')))
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := mem_prod_self_iff.1 core_arithmetic_eq_lem_20322
  refine ⟨_, inter_mem abelianHeightsDef_260 self_mem_nhdsWithin, (u1.and mvpolyPolyAbsDef_78).mono fun σ a x m x' m' ⟨s, _, e⟩ => ?_⟩
  obtain ⟨v1, v2, v3⟩ := wittMvpolyPolyDef_84 a.1 (complexAnalyticDef_38 (mk_mem_prod m.1 m'.1))
  rw [← pc x m.2, ← pc x' m'.2]
  exact congrArg (K.pt ·.2) (a.2 v2 v3 (funext fun l => by
    simp [CoreArithmeticNs812.hat, pc x m.2, pc x' m'.2, e, mul_div_cancel_right₀ s v1]))
include cn poly_prop_of_coeff_lem_4 polynomial_rings_eq_lem_4406
theorem core_arithmetic_eq_lem_236 (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (sp : IsMatrixLinearEventuallyPred32) (hq : q ∈ D.X) {c} (h : ArtinGaloisNs2082 c q) : ∃ (ρ C : ℝ) (m : ℕ) (G : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ)
    (φ : (ℂ ≃+* ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (G' : (ℂ ≃+* ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℂ), D.n < ρ ∧
    (∀ i, TendstoUniformlyOn (fun σ x => φ σ x i) (θ · i) norm_sum_eq_lem_28 (matrixLinearDef_486 D q ρ)) ∧ (∀ y ∈ matrixLinearDef_486 D q ρ, (G y).det ≠ 0 ∧
      ∀ x, Tendsto x norm_sum_eq_lem_28 (𝓝[D.X] y) → Tendsto (fun σ => G' σ (x σ)) norm_sum_eq_lem_28 (𝓝 (G y))) ∧ ∀ᶠ σ in norm_sum_eq_lem_28, K.CombinatoricsGraphNs80 (c σ) k θ (φ σ) ∧
    ConvexMeasureSitesNs2 K k θ (φ σ) (matrixLinearDef_486 D q ρ) σ ∧ ∀ x ∈ matrixLinearDef_486 D q ρ, ‖φ σ x‖ ≤ C ∧ ∀ y ∈ D.X, ConvexMeasureNs1122 (φ σ x) (σ ∘ θ y) → ∃ d : CoreArithmeticNs3204 D, d.σ = σ ∧
      d.y = y ∧ d.y' = x ∧ K.CombinatoricsGraphNs80 d k θ (φ σ) ∧ d.h * (G y).map σ = d.s ^ (k * m) • ((c σ).h * G' σ x) ∧
        K.lam d ^ k = K.lam (c σ) ^ k := by
  obtain ⟨⟨_, -, g2, coreArithmeticDef_2204⟩, -⟩ := IsMatrixSumEqPred2 D K _ _ _ B
  obtain ⟨⟨m, G⟩, g, matrixLinearDef_936⟩ := coreArithmeticDef_2204 q hq
  replace g : MatrixLinearNs70 D (k * m) G := g2 _ g
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨T, hT, t0⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 q hq
  choose O o φ h_mvpoly_poly_hyp_26 h_mem_hyp_3796 using fun i => (polynomial_rings_prop_lem_664 D K k (θ · i) q hq (by
    simpa only [mul_one] using (pf D K _ _ _ B q hq 1).1 (θ · i) (by rw [mul_one]; exact finrankSubmoduleDef_2 cn B i))).2.2 c h.1 h.2
  choose O' o' G' h_mem_hyp_2934 h_step_hyp_49720 using fun a l => (polynomial_rings_prop_lem_664 D K _ _ q hq ((pf D K _ _ _ B q hq m).2 G g a l)).2.2 c h.1 h.2
  have matrix_linear_le_lem_368 : ∀ f ∈ D.IsNormAbsExistsPred8, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  have mvpolyPolyDef_950 : Tendsto (fun a i => φ i a.1 a.2) (norm_sum_eq_lem_28 ×ˢ 𝓝[D.X] q) (𝓝 (θ q)) := tendsto_pi_nhds.2 fun i =>
    idealSubmoduleDef (h_mem_hyp_3796 i) (o i) (matrix_linear_le_lem_368 _ (b.artin_galois_prop_lem_1672 i) q hq) tendsto_fst tendsto_snd
  have core_arithmetic_eq_lem_9840 : Tendsto (fun a => (of fun i l => G' i l a.1 a.2)) (norm_sum_eq_lem_28 ×ˢ 𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i =>
    tendsto_pi_nhds.2 fun l => idealSubmoduleDef (h_step_hyp_49720 i l) (o' i l) (matrix_linear_le_lem_368 _ (g.1 i l) q hq) tendsto_fst tendsto_snd
  have prop_fld_68 : Tendsto G (𝓝[D.X] q) (𝓝 (G q)) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => matrix_linear_le_lem_368 _ (g.1 i l) q hq
  have d0 : ∀ᶠ M in 𝓝 (G q), M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne matrixLinearDef_936
  obtain ⟨_, u1, _, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := eventually_prod_iff.1 ((core_arithmetic_eq_lem_9840.eventually d0).and ((mvpolyPolyDef_950.eventually_ne (b.model.ne q hq)).and
    (((tendsto_finsetProd T fun i _ => tendsto_pi_nhds.1 mvpolyPolyDef_950 i).eventually_ne t0).and
      (mvpolyPolyDef_950.norm.eventually_le_const (lt_add_one _)))))
  obtain ⟨ρ, -, n, -, s, -⟩ := (poly_prop_of_coeff_lem_4 D q hq).2.2.2 _ ((core_arithmetic_eq_lem_20322.and (prop_fld_68.eventually d0)).and ((eventually_all.2 o).and
    (eventually_all.2 fun i => eventually_all.2 (o' i))))
  obtain ⟨op, p0, -⟩ := polynomial_rings_eq_lem_4406 D q hq ρ
  refine ⟨ρ, ‖θ q‖ + 1, m, G, fun σ x i => φ i σ x, fun σ x => of fun i l => G' i l σ x, n,
    fun i => (h_mem_hyp_3796 i).mono fun x a => (s a).2.1 i, fun y a => ⟨(s a).1.2, fun x t => tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun l => idealSubmoduleDef ((h_step_hyp_49720 i l).mono fun x a => (s a).2.2 i l) (op y a).2 (matrix_linear_le_lem_368 _ (g.1 i l) y a.1) tendsto_id t⟩,
    ((h.1.and u1).and ((eventually_all.2 h_mvpoly_poly_hyp_26).and (eventually_all.2 fun i => eventually_all.2 (h_mem_hyp_2934 i)))).mono
      fun σ ⟨⟨a, a'⟩, e, e'⟩ => ?_⟩
  have := sp D K _ _ _ B (c σ) (fun x i => φ i σ x) m G (fun x => of fun i l => G' i l σ x) _ g (fun i => (e i).1)
    (fun i l => (e' i l).1) op (inter_self (matrixLinearDef_486 D q ρ) ▸ (poly_prop_of_coeff_lem_4 D q hq).2.2.1 q hq ρ) (a.2.2.1.symm ▸ (p0 n).1)
    fun x u => ⟨fun i => (e i).2 x ((s u).2.1 i), fun i l => (e' i l).2 x ((s u).2.2 i l)⟩
  rw [a.1] at this
  have v := fun x u => wittMvpolyPolyDef_84 a' (s (a := x) u).1.1
  refine ⟨fun i => (e i).1, fun x u => ?_, fun x u => ⟨(v x u).2.2.2, fun y w => (this x u).2 y w (v x u).1⟩⟩
  obtain ⟨y, w, z⟩ := (this x u).1 𝒯 b ⟨T, hT, (v x u).2.2.1⟩ (v x u).2.1
  exact ((this x u).2 y w (v x u).1 z).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩
omit B
include rk
theorem poly_exists_lem_24 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (tensor_liouville_eq_lem : MatrixLinearNs1772) (el : IsAbsExistsPred82) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (pf : MatrixLinearNs1980) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (sp : IsMatrixLinearEventuallyPred32) (measurableDef_2 : IsPolyEqPred8) (un : MatrixStruct100)
    (mvpoly_poly_le_of_submodule_lem : IsPolynomialRingsExistsPred372) (witt_subspace_prop_lem_328 : IsAnalyticTendstoNormEventuallyPred) (mt : MvpolyPolyFinrankStruct22) : IsComplexAnalyticExistsPred34 := by
  intro D K k r θ B p hp
  have ne := fun q => sum_ne_zero_of_abs_lem det_deriv_eq_lem_6 ch artinGaloisDef_260 K hp.1 ((el D).1 p hp).1 (q := q)
  obtain ⟨c, hc⟩ := ne p hp.1
  obtain ⟨ρ, C, m, G, φ, G', n, t1, t2, g⟩ := core_arithmetic_eq_lem_236 (K := K) cn det_deriv_eq_lem_6 it poly_prop_of_coeff_lem_4 polynomial_rings_eq_lem_4406 B IsMatrixSumEqPred2 pf polynomial_rings_prop_lem_664 sp hp.1 hc
  obtain ⟨op, p0, -⟩ := polynomial_rings_eq_lem_4406 D p hp.1 ρ
  obtain ⟨p0, co⟩ := p0 n
  have pre : ∀ ρ, IsPreconnected (matrixLinearDef_486 D p ρ) := fun ρ => inter_self (matrixLinearDef_486 D p ρ) ▸ (poly_prop_of_coeff_lem_4 D p hp.1).2.2.1 p hp.1 ρ
  have pu := pre ρ
  refine ⟨ρ, ?_⟩
  generalize matrixLinearDef_486 D p ρ = U at t1 t2 g op p0 co pu ⊢
  have matrix_linear_le_lem_368 : ∀ f ∈ D.IsNormAbsExistsPred8, ∀ y ∈ D.X, ContinuousWithinAt f D.X y := fun f a y u => ((it D f).2.1 y u ((it D f).1.1 a.1 y u)).1
  obtain ⟨S, hS⟩ : ∃ S : (ℂ ≃+* ℂ) → ℕ → IsMatrixDetPrimeExistsPred2 D → IsMatrixDetPrimeExistsPred2 D, ∀ σ w f f', (c σ).y' = p → K.J (c σ) w f f' → (∀ x ∈ U, IsMatrixLinearEventuallyPred26 D f' x) →
      EqOn f' (S σ w f) U := ⟨fun σ w f => Classical.epsilon fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, IsMatrixLinearEventuallyPred26 D f' x,
    fun σ w f f' e a b => by
      have := Classical.epsilon_spec (p := fun f' => K.J (c σ) w f f' ∧ ∀ x ∈ U, IsMatrixLinearEventuallyPred26 D f' x) ⟨f', a, b⟩
      exact (it D _).2.2 _ _ op pu (fun x u => ⟨b x u, this.2 x u⟩) p p0 (e ▸ (cont_eq_zero_lem det_deriv_eq_lem_6 a).1 this.1)⟩
  have h_step_hyp_5946 : ∀ᶠ σ in norm_sum_eq_lem_28, EqOn (fun y i => S σ k (θ · i) y) (φ σ) U := (hc.1.and g).mono fun σ a x u => funext fun i =>
    (hS σ k _ _ a.1.2.2.1 (a.2.1 i) (a.2.2.1.artin_galois_prop_lem_1672 det_deriv_eq_lem_6 i) u).symm
  have al : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → IsMatrixDetPrimeExistsPred2 D), (∀ i, PolynomialRingsNs2058 D (k * j i) (f i)) →
      (∀ i, K.J (c σ) (k * j i) (f i) (S σ (k * j i) (f i))) ∧ ∀ x ∈ U, ∃ d, ArtinGaloisNs1958 K k θ (φ σ) σ x d ∧
        ∀ i, K.J d (k * j i) (f i) (S σ (k * j i) (f i)) := (hc.1.and g).mono fun σ ⟨a, b⟩ ι _ j f h => by
    have sumDef_200 : (c σ).y' ∈ U := a.2.2.1.symm ▸ p0
    obtain ⟨f', u, v⟩ := mvpoly_poly_le_of_submodule_lem D K k r θ B (c σ) (φ σ) U ι j f op co (by rw [a.1]; exact b.2.1) sumDef_200 b.1 h
    rw [a.1] at v
    have e := fun i => hS σ _ _ _ a.2.2.1 (u i) fun x m => (v x m).elim fun d z => z.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (z.2 i)
    refine ⟨fun i => IsCardProdExistsPred12 det_deriv_eq_lem_6 (u i) op sumDef_200 (e i), fun x m => ?_⟩
    obtain ⟨d, z, z'⟩ := v x m
    exact ⟨d, z, fun i => IsCardProdExistsPred12 det_deriv_eq_lem_6 (z' i) op (z.2.1.symm ▸ m) (e i)⟩
  have cg : ∀ j f, PolynomialRingsNs2058 D (k * j) f → ∀ q ∈ U, ∀ x, Tendsto x norm_sum_eq_lem_28 (𝓝[D.X] q) →
      Tendsto (fun σ => S σ (k * j) f (x σ)) norm_sum_eq_lem_28 (𝓝 (f q)) := fun j f h q hq x hx => by
    obtain ⟨A, a0, a⟩ := core_arithmetic_lt_lem_330 (K := K) det_deriv_eq_lem_6 rk B h
    obtain ⟨O, o, f', u, v⟩ := (polynomial_rings_prop_lem_664 D K _ f p hp.1 ((pf D K _ _ _ B p hp.1 j).1 f h)).2.2 c hc.1 hc.2
    obtain ⟨ρ', -, n', -, s, -⟩ := (poly_prop_of_coeff_lem_4 D p hp.1).2.2.2 _ (inter_mem o (op p p0).2)
    obtain ⟨op', p1, -⟩ := polynomial_rings_eq_lem_4406 D p hp.1 ρ'
    have w := al.mono fun σ b => b Unit (fun _ => j) (fun _ => f) fun _ => h
    have z : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ U, IsMatrixLinearEventuallyPred26 D (S σ (k * j) f) x ∧ ‖S σ (k * j) f x‖ ≤ A * C ^ j := ((w.and a).and g).mono
      fun σ b x m => (b.1.1.2 x m).elim fun d e => ⟨e.1.2.1 ▸ artin_galois_prop_lem_1672 det_deriv_eq_lem_6 (e.2 ()), (b.1.2 x d _ _ e.1 (e.2 ())).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b.2.2.2 x m).1 j) a0)⟩
    exact polynomial_rings_eq_lem_7176 witt_subspace_prop_lem_328 K op pu (fun x m => (it D f).1.1 h.1.1 x (op x m).1) z p0 (op' p (p1 n').1).2
      ((v.mono fun x m => (s m).1).congr ((((hc.1.and u).and w).and z).mono fun σ b => (it D _).2.2 _ _ op' (pre ρ')
        (fun x m => ⟨b.1.1.2.2 x (s m).1, (b.2 x (s m).2).1⟩) p (p1 n').1
          (b.1.1.1.2.2.1 ▸ (cont_eq_zero_lem det_deriv_eq_lem_6 b.1.1.2.1).1 (b.1.2.1 ())))) hq hx
  have : Nonempty (CoreArithmeticNs3204 D) := ⟨c (.refl ℂ)⟩
  suffices H : ∀ q ∈ U, ∃ d : (ℂ ≃+* ℂ) → CoreArithmeticNs3204 D, (∀ᶠ σ in norm_sum_eq_lem_28, (d σ).σ = σ ∧ (d σ).y = q ∧ K.lam (d σ) ^ k = K.lam (c σ) ^ k) ∧
      Tendsto (fun σ => (d σ).y') norm_sum_eq_lem_28 (𝓝 q) ∧ Tendsto (fun σ => (d σ).h) norm_sum_eq_lem_28 (𝓝 1) ∧
      (∀ w f, k ∣ w → PolynomialRingsNs2058 D w f → ∀ᶠ σ in norm_sum_eq_lem_28, K.J (d σ) w f (S σ w f)) ∧ ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in norm_sum_eq_lem_28, ∀ x ∈ O, ∀ x' ∈ O,
        ConvexMeasureNs1122 (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x' by
    choose! d hd using H
    exact ⟨S, d, n, fun q hq => ⟨((hd q hq).1.and (hd p p0).1).mono fun σ a => ⟨a.1.1, a.1.2.1, a.1.2.2.trans a.2.2.2.symm⟩,
      (hd q hq).2⟩, fun ι _ j f h => (al.and h_step_hyp_5946).mono fun σ a x m => ((a.1 ι j f h).2 x m).imp fun d z =>
        ⟨ArtinGaloisNs1958.polynomial_rings_eq_lem_78 det_deriv_eq_lem_6 z.1 op m a.2, z.2⟩⟩
  intro q hq
  have hx := (op q hq).1
  obtain ⟨c', hc'⟩ := ne q hx
  obtain ⟨ρ', _, _, _, ψ, _, n', s1, -, g'⟩ := core_arithmetic_eq_lem_236 (K := K) cn det_deriv_eq_lem_6 it poly_prop_of_coeff_lem_4 polynomial_rings_eq_lem_4406 B IsMatrixSumEqPred2 pf polynomial_rings_prop_lem_664 sp hx hc'
  obtain ⟨op', q0, -⟩ := polynomial_rings_eq_lem_4406 D q hx ρ'
  obtain ⟨⟨x, x1, core_arithmetic_le_lem_5742⟩, O, o, mvpolyPolyAbsDef_78⟩ := matrixDef (K := K) det_deriv_eq_lem_6 it B measurableDef_2 mt hx (inter_mem (op q hq).2 (op' q (q0 n').1).2)
    (fun i => ⟨(t1 i).mono inter_subset_left, (s1 i).mono inter_subset_right⟩)
    ((g.and g').mono fun σ a => ⟨fun y u => a.1.2.1 y u.1, fun y u => a.2.2.1 y u.2⟩)
  have contDef_48 := x1.eventually (op q hq).2
  have : norm_sum_eq_lem_28.NeBot := neBot_of_le (f := pure (RingEquiv.refl ℂ)) (le_inf ((pure_le_principal _).2 fun _ _ => rfl)
    (le_iInf fun z => tendsto_iff_comap.1 (tendsto_pure_nhds (fun σ : ℂ ≃+* ℂ => σ z) _)))
  obtain ⟨d, hd⟩ := (((g.and contDef_48).and ((hc'.1.and g').and core_arithmetic_le_lem_5742)).mono fun σ a => (a.1.1.2.2 _ a.1.2).2 q hx (by
    obtain ⟨-, ⟨⟨a1, a2, a3, -⟩, polynomial_rings_le_lem_1128, -⟩, s, s0, e⟩ := a
    obtain ⟨s', s1, e'⟩ := MatrixLinearNs1220.mvpoly_poly_eq_zero_lem_236 det_deriv_eq_lem_6 polynomial_rings_le_lem_1128
    rw [a1, a2, a3, e, smul_smul] at e'
    exact ⟨_, mul_ne_zero s1 s0, e'⟩)).choice
  have val : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ w f f', K.J (d σ) w f f' → σ (f q) = (d σ).s ^ w * f' (x σ) := hd.mono fun σ a w f f' h => by
    have := ((det_deriv_eq_lem_6 D K _).2.2.2.1 _ _ _ h).2.2.1
    rwa [a.1, a.2.1, a.2.2.1] at this
  have sk : ∀ j, Tendsto (fun σ => (d σ).s ^ (k * j)) norm_sum_eq_lem_28 (𝓝 1) := fun j => by
    obtain ⟨_, b, -⟩ := B.1
    obtain ⟨i, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne q hx)
    have a := idealSubmoduleDef (t1 i) (op q hq).2 (matrix_linear_le_lem_368 _ (b.artin_galois_prop_lem_1672 i) q hx) tendsto_id x1
    have := ((tendsto_eq_lem_626 (θ q i)).div a n).pow j
    rw [div_self n, one_pow] at this
    refine this.congr' ?_
    filter_upwards [hd, val, a.eventually_ne n] with σ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616
    exact (congrArg (· ^ j) ((div_eq_iff matrix_linear_mem_lem_616).2 (matrix_linear_ne_zero_lem_38 _ _ _ (matrix_linear_mem_lem_1776.2.2.2.1 i)))).trans (pow_mul _ _ _).symm
  refine ⟨d, hd.mono fun σ a => ⟨a.1, a.2.1, a.2.2.2.2.2⟩, (x1.mono_right nhdsWithin_le_nhds).congr'
    (hd.mono fun σ a => a.2.2.1.symm), ?_, ?_, _, inter_mem o (op q hq).2, (mvpolyPolyAbsDef_78.and h_step_hyp_5946).mono fun σ a y u y' u' e =>
      a.1 y u.1 y' u'.1 (by rw [← a.2 u.2, ← a.2 u'.2]; exact e)⟩
  · have u := mul_nonsing_inv _ (t2 q hq).1.isUnit
    have := ((sk m).smul (hc.2.mul ((t2 q hq).2 x x1))).mul (poly_tendsto_coeff_le_lem (G q)⁻¹)
    rw [one_smul, one_mul, u] at this
    refine this.congr' (hd.mono fun σ a => ?_)
    beta_reduce
    rw [← a.2.2.2.2.1, mul_assoc, ← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ), mul_one]
  rintro _ f ⟨j, rfl⟩ h
  obtain ⟨e, he, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨j₁, f₁, 𝒪, _, _, _, r1, matrix_linear_le_lem_2040, -, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, -⟩ := (rk D K k _ θ B).2 Unit (fun _ => j) (fun _ => f) (fun _ => h) q hx
  have one : ∀ w f, ∀ y ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D 1 w f y = f y := fun w f y u => by rw [MatrixLinearNs826.K.matrix_eq_lem_332, L.matrix_eq_lem_1670, MatrixLinearNs826.K.ideal_iff_lem_122 cn u]
  have sep : ∀ᶠ σ in norm_sum_eq_lem_28, ∀ β ∈ 𝒪, σ (CombinatoricsGraphNs1064.idealIdealDef D β (k * j₁) f₁ q) = (d σ).s ^ (k * j₁) * S σ (k * j₁) f₁ (x σ) → β = 1 :=
    (eventually_all_finset _).2 fun β b => (eq_or_ne β 1).elim (fun z => .of_forall fun _ _ => z) fun z =>
      (((tendsto_eq_lem_626 _).sub ((sk j₁).mul (cg j₁ f₁ r1 q hq x x1))).eventually_ne (sub_ne_zero.2 fun w => z (polynomial_rings_le_lem_1078 b matrix_linear_le_lem_2040
        (w.trans ((one_mul _).trans (one _ _ q hx).symm))))).mono fun σ w v => (w (sub_eq_zero.2 v)).elim
  filter_upwards [al, contDef_48, hd, val, sep] with σ a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056
  obtain ⟨d', u, v⟩ := (a1 Bool (cond · j j₁) (cond · f f₁) fun b => by cases b <;> assumption).2 _ a2
  obtain ⟨-, β, b, -, -, w⟩ := un D K k r θ B e (d σ) d' _ he a3.2.2.2.1 (u.1.trans a3.1.symm) (u.2.1.trans a3.2.2.1.symm) u.2.2
  obtain ⟨β', b', z⟩ := core_arithmetic_le_lem_1400 β b
  obtain rfl := polynomial_rings_le_lem_1056 β' b' ((congrArg σ (z q hx).1.symm).trans (polynomial_rings_le_lem_1128 _ _ _ ((w _ _ _).1 (v false))))
  exact matrix_det_prod_ne_zero_lem det_deriv_eq_lem_6 ((w _ _ _).1 (v true)) fun y m => ((z y m).2 ()).trans (one _ _ y m)

end PureShimura.MatrixLinearNs826.ComplexAnalyticNs50
