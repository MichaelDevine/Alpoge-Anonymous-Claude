import Proofs.WittSubspace.WittSubspaceNs492SubmoduleEqPred10
import Proofs.SchemesCurves.SchemesCurvesNs14PolynomialRingsNs2236
import Proofs.ArtinGalois.PolynomialRingsNs24ArtinGaloisEq
import Proofs.ComplexAnalytic.TorusFourierNs22AbsNeZero
import Proofs.SchemesCurves.TorusFourierNs22SumProdEq

section

open ExplicitBounds.SchemesCurvesNs14 ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.WittSubspaceNs492

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def schemesCurvesDef_310 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem schemes_curves_eq_lem_524 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : schemesCurvesDef_310 d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * schemesCurvesDef_310 d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [schemesCurvesDef_310, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem diff_on_diff_prod_mem_lem_2 {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem diff_on_diff_eq_lem_44 {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => schemesCurvesDef_310 d β (τ z) (y z) (b z)) V :=
  ((diff_on_diff_prod_mem_lem_2 _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure SchemesCurvesNs344 (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  val_lt_lem_294 : IsOpen A
  matrix_linear_exists_lem_198 : IsCompact D
  diff_on_diff_fld : DifferentiableOn ℂ τ A
  matrix_exists_lem_224 : Differentiable ℂ y
  polynomial_rings_iff_lem_290 : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  convex_measure_exists_lem_240 : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def schemesCurvesDef_256 (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * schemesCurvesDef_310 d β (τ z) (y z) 1

theorem SchemesCurvesNs344.norm_exists_of_compact_lem (h : SchemesCurvesNs344 A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖schemesCurvesDef_256 τ y d c z‖ ≤ C ^ d * ‖schemesCurvesDef_256 τ y d c w‖ := by
  choose V b p PolynomialRingsNs1990 MatrixLinearNs1474 mvpoly_poly_eq_lem_1986 p1 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using h.loc
  choose K N K1 WittSubspaceWeightNs10 K2 PolynomialRingsNs1298 using fun x => diff_on_diff_norm_exists_lem_2 (PolynomialRingsNs1990 x) (MatrixLinearNs1474 x) (mvpoly_poly_eq_lem_1986 x)
    (polynomial_rings_eq_lem_4406 x x (MatrixLinearNs1474 x))
  obtain ⟨T, -, hT⟩ := h.matrix_linear_exists_lem_198.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (WittSubspaceWeightNs10 x)) ((PolynomialRingsNs1990 x).mem_nhds (MatrixLinearNs1474 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (polynomial_rings_eq_lem_3516 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := h.polynomial_rings_iff_lem_290 z
  obtain ⟨γ, h_mem_hyp_2934, h_step_hyp_49720⟩ := h.convex_measure_exists_lem_240 l l1
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := Set.mem_iUnion₂.1 (hT sqrtNormIntegralDef)
  obtain ⟨K', N', linear_recurrence_eq_lem_486, n1, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ :=
    diff_on_diff_norm_exists_lem_2 ((isOpen_interior.inter (PolynomialRingsNs1990 x)).inter h.val_lt_lem_294)
    ⟨core_arithmetic_le_lem_5742, (h_step_hyp_49720 _).1.1 (by simpa using hz)⟩ ((mvpoly_poly_eq_lem_1986 x).mono fun _ h => h.1.2) (polynomial_rings_eq_lem_4406 x _ core_arithmetic_le_lem_5742.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((mvpoly_poly_eq_lem_1986 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := linear_recurrence_eq_lem_486.exists_bound_of_continuousOn (((mvpoly_poly_eq_lem_1986 x).continuousOn.mono
    fun w hw => (linear_recurrence_eq_lem_500 w hw).1.1.2).inv₀ fun w hw => (linear_recurrence_eq_lem_500 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_mem_hyp_2934.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have diff_on_diff_fld := h.diff_on_diff_fld
  have dp := p1 x
  have matrix_exists_lem_224 := h.matrix_exists_lem_224
  have cont_sum_eq_lem_2 := mvpoly_poly_eq_lem_1986 x
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := linear_recurrence_eq_lem_320 (schemesCurvesDef_256 τ y d c) (DifferentiableOn.mono (by
    unfold schemesCurvesDef_256
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', complexAnalyticDef_128, complexAnalyticDef_66⟩ := PolynomialRingsNs1298 x (fun z => ∑ β, c β * schemesCurvesDef_310 d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (linear_recurrence_eq_lem_500 w abelianHeightsDef_260).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * schemesCurvesDef_310 d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * schemesCurvesDef_256 τ y d c w := fun w a a' => by
    rw [(polynomial_rings_eq_lem_3516 x w a a').2, schemesCurvesDef_256, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := schemes_curves_eq_lem_524 d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : schemesCurvesDef_256 τ y d c z' = γ (z' - l) ^ d * schemesCurvesDef_256 τ y d c (z' - l) := by
    rw [schemesCurvesDef_256, schemesCurvesDef_256, Finset.mul_sum, ← sub_add_cancel z' l, (h_step_hyp_49720 _).2.1,
      (h_step_hyp_49720 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := schemes_curves_eq_lem_524 d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 complexAnalyticDef_128, ?_⟩
  rw [e w (linear_recurrence_eq_lem_500 w abelianHeightsDef_260).1.1.2 (linear_recurrence_eq_lem_500 w abelianHeightsDef_260).2, e w' (K2 x w' complexAnalyticDef_128).1 (K2 x w' complexAnalyticDef_128).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (linear_recurrence_eq_lem_500 w abelianHeightsDef_260).2) _), ← inv_pow,
    ← norm_inv] at complexAnalyticDef_66
  have a1 := hM w' complexAnalyticDef_128
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w abelianHeightsDef_260
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have polynomial_rings_le_lem_1128 := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (complexAnalyticDef_38.trans (complexAnalyticDef_66.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem SchemesCurvesNs344.norm_exists_lem_162 (h : SchemesCurvesNs344 A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => schemesCurvesDef_256 τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, schemesCurvesDef_256 τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h.norm_exists_of_compact_lem
  obtain ⟨δ, δ0, hδ⟩ := linear_recurrence_eq_lem_486.exists_cthickening_subset_open h.val_lt_lem_294 linear_recurrence_eq_lem_500
  obtain ⟨S, a1, a2, a3⟩ := linear_recurrence_eq_lem_486.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖schemesCurvesDef_256 τ y d c z‖ ≤ 2 ^ (L * d) * ‖schemesCurvesDef_256 τ y d c w‖ := by
    choose! N WittSubspaceWeightNs10 C hC using linear_recurrence_eq_lem_320
    obtain ⟨T, t1, t2⟩ := (linear_recurrence_eq_lem_486.cthickening (r := δ)).elim_nhds_subcover N fun x hx => WittSubspaceWeightNs10 x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z core_arithmetic_le_lem_5742).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans linear_recurrence_eq_lem_500, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := linear_recurrence_eq_lem_320 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have polynomial_rings_prop_lem_664 : DifferentiableOn ℂ (schemesCurvesDef_256 τ y d c) A := by
    have diff_on_diff_fld := h.diff_on_diff_fld
    have matrix_exists_lem_224 := h.matrix_exists_lem_224
    unfold schemesCurvesDef_256
    fun_prop
  replace hL := hL d c
  clear hC
  generalize schemesCurvesDef_256 τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := linear_recurrence_eq_lem_486.exists_isMaxOn ⟨k, hk⟩ (polynomial_rings_prop_lem_664.continuousOn.mono linear_recurrence_eq_lem_500).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 matrix_linear_mem_lem_1776)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have matrixLinearDef_936 : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (polynomial_rings_prop_lem_664.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [matrixLinearDef_936, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (matrix_linear_ne_zero_lem_38 hk) (by positivity)))
    (by
      simp only [matrixLinearDef_936, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [matrixLinearDef_936, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := matrix_linear_ne_zero_lem_38 hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem SchemesCurvesNs344.mvpoly_poly_ne_zero_of_finrank_lem (h : SchemesCurvesNs344 A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.norm_exists_lem_162
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => norm_sum_eq_zero_of_finrank_lem (fun β x =>
    schemesCurvesDef_310 k β (τ x) (y x) 1) (a := a)
    (fun β => analytic_prop_of_diff_on_diff_lem_4 h.val_lt_lem_294 (by
      have diff_on_diff_fld := h.diff_on_diff_fld
      have matrix_exists_lem_224 := h.matrix_exists_lem_224
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have matrixLinearDef_166 : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu sumDef_200 => ?_⟩
  · simpa [coeff_sum, coeff_monomial, matrixLinearDef_166.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k sumDef_200) ?_
  rw [mul_zero, ← this, schemesCurvesDef_256, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, schemesCurvesDef_310, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ sumDef_200 (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end ExplicitBounds.WittSubspaceNs492

end

section

open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem schemes_curves_iff_lem_120 {x : MatrixStruct42 (Fin g)} :
    x ∈ wittSubspaceDef_940 g ↔ ∃ l, x = wittSubspaceDef_170 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [wittSubspaceDef_170]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [wittSubspaceDef_170]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [wittSubspaceDef_170]⟩

def IsSchemesCurvesIffPred (g : ℕ) : WittSubspaceStruct296 (Fin g) →+ MatrixStruct42 (Fin g) :=
  AddMonoidHom.mk' wittSubspaceDef_998 fun a b => by ext <;> simp [wittSubspaceDef_998]

theorem schemes_curves_iff_lem_82 {n : ℕ} {a : WittSubspaceStruct296 (Fin g)} :
    n • wittSubspaceDef_998 a ∈ wittSubspaceDef_940 g ↔ n • a ∈ submoduleMatrixPrimeDef _ := by
  rw [complex_analytic_iff_lem_10, ← schemes_curves_iff_lem_120]
  exact iff_of_eq (congrArg _ (map_nsmul (IsSchemesCurvesIffPred g) n a).symm)

theorem schemes_curves_iff_lem_100 {a : WittSubspaceStruct296 (Fin g)} :
    wittSubspaceDef_998 a ∈ wittSubspaceDef_940 g ↔ a ∈ submoduleMatrixPrimeDef _ := by
      simpa using schemes_curves_iff_lem_82 (n := 1)

theorem schemes_curves_exists_lem_90 {n : ℕ} (hn : n ≠ 0) {x : MatrixStruct42 (Fin g)}
    (h : n • x ∈ wittSubspaceDef_940 g) : ∃ a, wittSubspaceDef_998 a = x := by
  obtain ⟨l, hl⟩ := schemes_curves_iff_lem_120.1 h
  exact complex_analytic_exists_lem_112 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem schemes_curves_mem_lem_140 {U : MatrixStruct42 (Fin g) →ₗ[ℝ] MatrixStruct42
    (Fin g)} (h : ∀ l ∈ wittSubspaceDef_940 g, U l ∈ wittSubspaceDef_940 g) :
    ∃ U' : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g),
      (∀ a, wittSubspaceDef_998 (U' a) = U (wittSubspaceDef_998 a)) ∧ ∀ l ∈ submoduleMatrixPrimeDef _,
      U' l ∈ submoduleMatrixPrimeDef _ := by
  choose f hf using fun a : WittSubspaceStruct296 (Fin g) => show ∃ b, IsSchemesCurvesIffPred g b = U (IsSchemesCurvesIffPred g a) by
    obtain ⟨m, m0, hm⟩ := complex_analytic_ne_zero_lem_14 a
    exact schemes_curves_exists_lem_90 m0 (map_nsmul U m _ ▸ h _
      (schemes_curves_iff_lem_82.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => inj_eq_lem_38 (show IsSchemesCurvesIffPred g _ = IsSchemesCurvesIffPred g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => schemes_curves_iff_lem_100.1 ?_⟩
  exact (congrArg (· ∈ wittSubspaceDef_940 g) (hf l)).mpr (h _ (schemes_curves_iff_lem_100.2 hl))

theorem schemes_curves_eq_lem_2660 (h : ComplexAnalyticNs12 Ω) {n : ℕ} (hn : n ≠ 0)
    {U : WittSubspaceStruct296 (Fin g) →ₗ[ℚ] WittSubspaceStruct296 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ submoduleMatrixPrimeDef _ → U a - a ∈ submoduleMatrixPrimeDef _)
      {a : WittSubspaceStruct296 (Fin g)} (ha : n • a ∈ submoduleMatrixPrimeDef _) :
    matrixDef_518 Ω (wittSubspaceDef_998 (U a)) = matrixDef_518 Ω (wittSubspaceDef_998 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := complex_analytic_eq_lem_374 ha hμ
  have := (schemes_curves_eq_lem_1198 h one_ne_zero).convex_measure_exists_lem_240 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + wittSubspaceDef_194 a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [wittSubspaceDef_194, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, core_arithmetic_eq_lem_5658 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), matrix_linear_ne_zero_lem_794, one_mul]

end ExplicitBounds.WittSubspaceNs492

end

section

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : MatrixStruct42 (Fin g)} {n : ℕ}

theorem schemes_curves_iff_lem_234 : a ∈ wittSubspaceDef_940 g ↔ ∃ l, wittSubspaceDef_170 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' wittSubspaceDef_170 fun _ _ =>
    core_arithmetic_lt_lem_298 _ _).range.closure_eq a :)

noncomputable def schemesCurvesDef_86 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem abs_le_lem_766 (i) : schemesCurvesDef_86 g i ∈ wittSubspaceDef_940 g := by
  rcases i with i | i
  · exact schemes_curves_iff_lem_234.2 ⟨(Pi.single i 1, 0), by
      rw [complex_analytic_eq_lem_194]; ext j <;> simp [schemesCurvesDef_86]⟩
  · exact schemes_curves_iff_lem_234.2 ⟨(0, Pi.single i 1), by
      rw [complex_analytic_eq_lem_572]; ext j <;> simp [schemesCurvesDef_86]⟩

theorem schemes_curves_le_lem_188 {G : AddSubgroup (MatrixStruct42 (Fin g))} (h : ∀ i,
    schemesCurvesDef_86 g i ∈ G) : wittSubspaceDef_940 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := schemes_curves_iff_lem_234.1 ha
  rw [← (schemesCurvesDef_86 g).sum_repr (wittSubspaceDef_170 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [schemesCurvesDef_86, wittSubspaceDef_170, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [schemesCurvesDef_86, wittSubspaceDef_170, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem schemes_curves_iff_lem_228 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    IsWittSubspacePropPred54 j σ a a' ↔ SchemesCurvesPointsNs2.schemesCurvesDef_528 B _ (artin_galois_eq_lem_9052 hσ) (j a) = j a' :=
  ⟨fun k => SchemesCurvesPointsNs2.ext k, fun k => congrArg SchemesCurvesPointsNs2.schemesCurvesDef k⟩

noncomputable def IsSchemesCurvesNeZeroPred12 (g : ℕ) : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * wittSubspaceDef_82 a b) (fun _ _ _ => by
    rw [core_arithmetic_eq_lem_16490, mul_add])
    (fun _ _ _ => by rw [core_arithmetic_eq_lem_12668, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [core_arithmetic_eq_lem_17964, mul_add])
    fun _ _ _ => by rw [core_arithmetic_eq_lem_21946, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (MatrixStruct42 (Fin g))}

theorem schemes_curves_eq_lem_1558 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • schemesCurvesDef_86 g i) (m • schemesCurvesDef_86 g i') = A' (m • schemesCurvesDef_86 g i)
      (m • schemesCurvesDef_86 g i')) : A = A' :=
  LinearMap.ext_basis (schemesCurvesDef_86 g) (schemesCurvesDef_86 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end ExplicitBounds.WittSubspaceNs492

end

section
open ExplicitBounds.AbelianVariety ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
namespace ExplicitBounds.WittSubspaceNs492

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : artinGaloisDef_1604} {e : artinGaloisDef_782 →+* ℂ} {B : SchemesCurvesPointsNs M}
    {w : B.X ⟶ B.X}
  {j : MatrixStruct42 (Fin g) →+ SchemesCurvesPointsNs2 B (e.comp (algebraMap M artinGaloisDef_782))} {σ : RingAut ℂ}

theorem schemes_curves_exists_lem_236 {a : MatrixStruct42 (Fin g)} (h : a ∈ wittSubspaceDef_940 g) :
    ∃ l, wittSubspaceDef_170 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, core_arithmetic_eq_zero_lem_726⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, core_arithmetic_lt_lem_298 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [wittSubspaceDef_170]⟩

theorem schemes_curves_prop_lem_620 (A : MatrixStruct42 (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    IsSubmoduleEqPred10 ((wittSubspaceDef_940 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := schemes_curves_exists_lem_236 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (wittSubspaceDef_170 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (wittSubspaceDef_170 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := complex_analytic_eq_zero_lem_26 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact linear_recurrence_eq_lem_96 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem cont_eq_lem_178 (h : ComplexAnalyticNs12 Ω) {l : MatrixStruct42 (Fin g)}
    (hl : l ∈ wittSubspaceDef_940 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, matrixDef_642 4 Ω (z + matrixDef_640 Ω l) = c z • matrixDef_642 4 Ω z := by
  obtain ⟨l, rfl⟩ := schemes_curves_exists_lem_236 hl
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  refine ⟨fun z =>
    (wittSubspaceDef_304 (((4 : ℕ) : ℂ) ^ 2 * (matrixDef_856 (P.symm z + wittSubspaceDef_170 l).1 ⬝ᵥ P
      (P.symm z + wittSubspaceDef_170 l))))⁻¹ *
    (wittSubspaceDef_304 (((4 : ℕ) : ℂ) ^ 2 * wittSubspaceDef_82 (P.symm z) (wittSubspaceDef_170 l)) *
      wittSubspaceDef_304 (((4 : ℕ) : ℂ) ^ 2 * (matrixDef_856 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := diff_eq_lem_22.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => matrix_linear_ne_zero_lem_250 _) ?_ <;>
      simp only [wittSubspaceDef_82, matrixDef_856, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.complex_analytic_eq_lem_894 (m := 4) (by decide) a l
    rw [h.complex_analytic_eq_lem_366,
      h.complex_analytic_eq_lem_366, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (matrix_linear_ne_zero_lem_250 _)]

theorem schemes_curves_eq_lem_2578 {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : WittSubspaceStruct80 2 x) (σ : RingAut ℂ) :
    WittSubspaceStruct80 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end ExplicitBounds.WittSubspaceNs492

end

end
