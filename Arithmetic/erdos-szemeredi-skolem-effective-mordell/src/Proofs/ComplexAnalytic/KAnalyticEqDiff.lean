import Proofs.MatrixLinear.KMatrixLinearNs1282
import Proofs.ConvexMeasure.KDiffDiffOn
import Proofs.MatrixLinear.KMatrixLinearEqPart3

namespace CoreArithmeticNs1168.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem analytic_eq_of_diff_on_diff_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_hyp_61992 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, MatrixLinearNs1282 (Ω u)) : AnalyticOnNhd ℂ (fun u => matrixLinearDef_20 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold matrixLinearDef_20
  refine analytic_sum_eq_of_diff_on_diff_lem hU (fun l => ?_) fun u hu => ?_
  · refine diff_eq_lem_84.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_step_hyp_61992 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((h_step_hyp_61992 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), exp_abs_sum_eq_lem_2.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact exp_norm_le_of_matrix_lem_34 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analytic_eq_of_diff_on_diff_lem_10 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_hyp_61992 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, MatrixLinearNs1282 (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => abelianHeightsDef_556 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => convex_measure_exists_lem_240 (Ω u) (IsConvexMeasureExistsPred2 b) i) U := by
    intro i
    simp only [convex_measure_exists_lem_240, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_step_hyp_61992 i j).mul_const _).add_const _
  unfold abelianHeightsDef_556
  refine AnalyticOnNhd.mul (analytic_prop_of_diff_on_diff_lem_2 hU ?_) (analytic_eq_of_diff_on_diff_lem_6 hU h_step_hyp_61992 ?_ h)
  · refine diff_eq_lem_84.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem MatrixLinearNs1282.polynomial_rings_prop_lem_1754 (h : MatrixLinearNs1282 Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = convex_measure_exists_lem_240 Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := convex_measure_exists_lem_240 Ω
      map_add' := matrix_linear_eq_lem_7036
      map_smul' := fun c a => by
        rw [matrix_linear_eq_lem_5394]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : convex_measure_exists_lem_240 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← matrix_linear_eq_lem_12622]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [convex_measure_exists_lem_240, artinGaloisDef_132] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [convex_measure_exists_lem_240, h2, artinGaloisDef_132, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem core_arithmetic_eq_of_matrix_lem_796 (k : ℝ) (a b : V n) (F : V n → ℂ) :
    mvpoly_poly_eq_lem_4 k a (mvpoly_poly_eq_lem_4 k b F) = ex (k * sym b a) • mvpoly_poly_eq_lem_4 k (a + b) F := by
  funext x
  simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958, matrix_linear_eq_lem_4258,
    matrix_linear_eq_lem_10470, add_assoc x]
  congr 2
  push_cast; ring

theorem ComplexAnalyticNs154.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs1282 Ω) (hF : ComplexAnalyticNs154 Ω k F) (b : V n) : ComplexAnalyticNs154 Ω k (mvpoly_poly_eq_lem_4 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (artinGaloisDef_132 b.1 ⬝ᵥ z) + artinGaloisDef_132 b.1 ⬝ᵥ convex_measure_exists_lem_240 Ω b)) * f (z + convex_measure_exists_lem_240 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (diff_eq_lem_84.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.mvpoly_poly_eq_lem_4]
    rw [e, matrix_linear_eq_lem_7036, ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958]
    congr 2
    rw [Prod.fst_add, matrix_linear_eq_lem_7634, add_dotProduct, dotProduct_add, dotProduct_add,
      matrix_linear_eq_lem_1368 h.1 a b, matrix_linear_eq_zero_lem_1178 a b]
    push_cast; ring

theorem ComplexAnalyticNs154.cont_eq_lem_16 (hF : ComplexAnalyticNs154 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (convex_measure_exists_lem_240 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (diff_eq_lem_84.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, artinGaloisDef_132]; fun_prop

theorem ComplexAnalyticNs154.add {G : V n → ℂ} (hF : ComplexAnalyticNs154 Ω k F) (hG : ComplexAnalyticNs154 Ω k G) : ComplexAnalyticNs154 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem ComplexAnalyticNs154.smul (hF : ComplexAnalyticNs154 Ω k F) (c : ℂ) : ComplexAnalyticNs154 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem ComplexAnalyticNs154.core_arithmetic_ne_zero_lem_12 (h : MatrixLinearNs1282 Ω) {k' : ℝ} {G : V n → ℂ} (hF : ComplexAnalyticNs154 Ω k F) (hG : ComplexAnalyticNs154 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have matrix_eq_lem_2288 : f (convex_measure_exists_lem_240 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [matrix_linear_ne_zero_lem_362, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_prop_of_diff_on_diff_lem_2 isOpen_univ hg.differentiableOn
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : g =ᶠ[nhds (convex_measure_exists_lem_240 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne matrix_eq_lem_2288] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) matrix_linear_eq_of_mvpoly_poly_lem_12
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem (h : MatrixLinearNs1282 Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, MatrixLinearNs1282 (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, ComplexAnalyticNs154 (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, convex_measure_exists_lem_240 (W i) (T i a) = M i *ᵥ convex_measure_exists_lem_240 Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    ComplexAnalyticNs154 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (artinGaloisDef_132 (T i a).1 ᵥ* M i) - (k : ℂ) • artinGaloisDef_132 a.1
  have core_arithmetic_eq_lem_15176 : ∀ a b, v a ⬝ᵥ convex_measure_exists_lem_240 Ω b =
      ∑ i, (l i : ℂ) * (artinGaloisDef_132 (T i a).1 ⬝ᵥ convex_measure_exists_lem_240 (W i) (T i b)) - k * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ convex_measure_exists_lem_240 Ω b = v b ⬝ᵥ convex_measure_exists_lem_240 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_1368 h.1 a b]
    simp only [fun i => matrix_linear_eq_lem_1368 (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (convex_measure_exists_lem_240 Ω a) = v a ⬝ᵥ convex_measure_exists_lem_240 Ω a := by
    intro a
    change _ = ∑ j, v a j * convex_measure_exists_lem_240 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (diff_eq_lem_84.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← sum_prod_mem_lem_24, ← mul_assoc, ← matrix_linear_eq_lem_4958, hq, core_arithmetic_eq_lem_15176]
    simp only [hM]
    congr 2
    ring

theorem MatrixLinearNs1282.artin_galois_prop_lem_1672 (h : MatrixLinearNs1282 Ω) : ComplexAnalyticNs154 Ω 1 (CoreArithmeticNs1748 Ω) := by
  refine ⟨matrixLinearDef_20 Ω, ?_, fun a => by simp [CoreArithmeticNs1748]⟩
  have := analytic_eq_of_diff_on_diff_lem_6 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem MatrixLinearNs1282.complex_analytic_eq_lem_544 (h : MatrixLinearNs1282 Ω) (l : (n → ℤ) × (n → ℤ)) :
    mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • CoreArithmeticNs1748 Ω := by
  funext a
  simp only [mvpoly_poly_eq_lem_4, CoreArithmeticNs1748, Pi.smul_apply, smul_eq_mul]
  rw [matrix_linear_eq_lem_7036, matrix_linear_eq_lem_5640 h.1, ← matrix_linear_eq_lem_3028, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958]
  congr 2
  have e : artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) =
      artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ Ω *ᵥ artinGaloisDef_132 (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [convex_measure_exists_lem_240, dotProduct_add]; simp [artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]
  rw [Prod.fst_add, matrix_linear_eq_lem_7634, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    matrix_linear_eq_lem_1368 h.1 a (polynomial_rings_ne_zero_of_matrix_abs_lem l), matrix_linear_eq_zero_lem_1178 a (polynomial_rings_ne_zero_of_matrix_abs_lem l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem complex_analytic_eq_lem_968 (a : V n) : CoreArithmeticNs1748 Ω (-a) = CoreArithmeticNs1748 Ω a := by
  simp only [CoreArithmeticNs1748, matrix_linear_eq_lem_3146, matrix_linear_eq_lem_1004, Prod.fst_neg, matrix_linear_eq_lem_13724, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem MatrixLinearNs1282.complex_analytic_eq_lem_190 (h : MatrixLinearNs1282 Ω) (m : ℕ) (a : V n) :
    suppCoeffDef m Ω a = ex (m ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) • abelianHeightsDef_556 m Ω (convex_measure_exists_lem_240 Ω a) := by
  funext b
  simp only [suppCoeffDef, abelianHeightsDef_556, mvpoly_poly_eq_lem_4, CoreArithmeticNs1748, Pi.smul_apply, smul_eq_mul]
  have e := matrix_linear_eq_lem_1368 h.1 ((m : ℝ) • a) (IsConvexMeasureExistsPred2 b)
  rw [matrix_linear_eq_lem_7036, ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958, Prod.fst_add,
    matrix_linear_eq_lem_7634, add_dotProduct, dotProduct_add, dotProduct_add, e,
    matrix_linear_eq_zero_lem_1178 ((m : ℝ) • a) (IsConvexMeasureExistsPred2 b), matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem MatrixLinearNs1282.complex_analytic_eq_lem_546 (h : MatrixLinearNs1282 Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    suppCoeffDef m Ω (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex (m ^ 2 * sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) • suppCoeffDef m Ω a := by
  funext b
  have e1 : (m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem ((m : ℤ) • l) := by
    ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have matrix_linear_eq_lem_9940 := congrFun (h.complex_analytic_eq_lem_544 ((m : ℤ) • l)) ((m : ℝ) • a + IsConvexMeasureExistsPred2 b)
  rw [e2, one_smul, ← e1] at matrix_linear_eq_lem_9940
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • IsConvexMeasureExistsPred2 b = polynomial_rings_ne_zero_of_matrix_abs_lem (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, IsConvexMeasureExistsPred2] <;> field_simp
      exact ⟨_, by rw [← matrix_linear_eq_lem_10952, this, matrix_linear_eq_lem_9828]⟩
  simp only [suppCoeffDef, mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul] at matrix_linear_eq_lem_9940 ⊢
  rw [← matrix_linear_eq_lem_9940, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_4958,
    ← matrix_linear_eq_lem_4958]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← sum_prod_mem_lem_78 N, ← matrix_linear_eq_lem_4958]
  congr 1
  simp only [matrix_linear_eq_lem_10470, matrix_linear_eq_lem_10952, matrix_linear_eq_lem_4620,
    matrix_linear_eq_zero_lem_1178 a (polynomial_rings_ne_zero_of_matrix_abs_lem l), matrix_linear_eq_zero_lem_1178 (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l)]
  have : (N : ℂ) = (m : ℂ) * (sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem abs_eq_lem_938 : Dense {a : V n | IsRat a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem] <;> field_simp

end CoreArithmeticNs1168.K
