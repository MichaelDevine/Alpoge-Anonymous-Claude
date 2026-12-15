import Proofs.MatrixLinear.MatrixLinearNs1976MatrixLinearMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs1418Const
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart4

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.MatrixLinearNs1976
open MatrixLinearNs2372 Matrix Complex MvPolynomial CoreArithmeticNs1418.P Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 complexAnalyticDef_106 sym ArtinGaloisNs2080 sumDef_598)
variable {g M b : ℕ}

theorem complex_analytic_eq_of_mvpoly_poly_lem_16 {σ : Type} {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = k := by
    rw [← hP (mem_support_iff.1 hd)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem tot_deg_le_of_mvpoly_poly_lem_80 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {D : ℕ} {B : ℝ}
    (h : ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖eval t P‖ ≤ B * ρ ^ D) : P.totalDegree ≤ D := by
  by_contra! hD
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hD
  have h0 : P ≠ 0 := by rintro rfl; simp at hD
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
  refine mem_support_iff.1 hm ?_
  suffices homogeneousComponent P.totalDegree P = 0 by
    have := congrArg (fun P : MvPolynomial σ ℂ => P.coeff m) this
    simp only [coeff_homogeneousComponent] at this
    rw [if_pos (show m.degree = P.totalDegree from e.symm)] at this
    simpa using this
  refine MvPolynomial.funext fun t => ?_
  let F : ℝ → ℂ := fun y => ∑ i ∈ Finset.range (P.totalDegree + 1),
    (y : ℂ) ^ (P.totalDegree - i) * eval t (homogeneousComponent i P)
  have h1 : F 0 = eval t (homogeneousComponent P.totalDegree P) := by
    simp only [F]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => by
      rw [ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), zero_mul]]
    simp
  have h2 : Tendsto (fun y => ‖F y‖) (𝓝[>] 0) (𝓝 ‖F 0‖) :=
    (show Continuous fun y => ‖F y‖ by fun_prop).continuousWithinAt
  have h3 : Tendsto (fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1)) (𝓝[>] 0) (𝓝 (B * (‖t‖ + 1) ^ D * 0 ^ (r + 1))) :=
    (show Continuous fun y : ℝ => B * (‖t‖ + 1) ^ D * y ^ (r + 1) by fun_prop).continuousWithinAt
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e1 : F y = (y : ℂ) ^ P.totalDegree * eval (fun i => (y : ℂ)⁻¹ * t i) P := by
      rw [← congrArg (eval _) (sum_homogeneousComponent P), map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [complex_analytic_eq_of_mvpoly_poly_lem_16 (homogeneousComponent_isHomogeneous i P), ← mul_assoc, inv_pow,
        pow_sub₀ _ hy0 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have hy1 := hy.1
    have := h (fun i => (y : ℂ)⁻¹ * t i) (y⁻¹ * (‖t‖ + 1))
      (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hy.1).2 hy.2.le) (by simp)) fun i => by
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hy.1.le]
        gcongr
        linarith [norm_le_pi_norm t i]
    rw [e1, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy.1.le, hr]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
    rw [mul_pow, inv_pow]
    field_simp
    ring)
  rw [h1] at h4
  simpa using h4

theorem det_prod_eq_of_sum_lem_2 {κ : Type} [Fintype κ] (Z : Fin g → κ → ℂ) (w : κ → Fin g → ℂ) :
    (of fun i => ∑ d, Z i d • w d).det = ∑ e : Fin g → κ, (∏ i, Z i (e i)) * (of fun j a => w (e a) j).det := by
  refine ((detRowAlternating (n := Fin g) (R := ℂ)).toMultilinearMap.map_sum fun i d => Z i d • w d).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [MultilinearMap.map_smul_univ, ← det_transpose]
  rfl

abbrev U (g : ℕ) := ↥(Prod.fst ⁻¹' ConvexMeasureNs1340 g : Set (complexAnalyticDef_90 g × ℂ))
def polynomialRingsDef_766 (M : ℕ) (x : complexAnalyticDef_90 g × ℂ) : MatrixLinearNs1568 g M ⊕ (Fin g → MatrixLinearNs1568 g M) → ℂ :=
  Sum.elim (fun c => exp x.2 * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym x.1) c) fun e => exp x.2 ^ (g + 2) * tac_step_4 M e (sym x.1)
def Y (g M : ℕ) (a : MatrixLinearNs1568 g M ⊕ (Fin g → MatrixLinearNs1568 g M)) (x : U g) : ℂ := polynomialRingsDef_766 M x.1 a

theorem complex_analytic_ne_zero_of_mvpoly_poly_lem {σ X : Type} (z : σ → X → ℂ) (P : MvPolynomial σ ℂ) (x : X) : aeval z P x = eval (fun a => z a x) P :=
  comp_aeval_apply z (Pi.evalAlgHom ℂ (fun _ => ℂ) x) P
theorem mvpoly_poly_coeff_mem_lem_72 {X : Type} {f : X → ℂ} (h : ∀ x, f x ≠ 0) : f ∈ nonZeroDivisors (X → ℂ) :=
  (Pi.isUnit_iff.2 fun x => (h x).isUnit).mem_nonZeroDivisors

theorem mvpoly_poly_prime_eq_lem_4 {E ν : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} (f : E → ν → ℂ) (ho : IsOpen s)
    (hc : IsPreconnected s) (hf : ∀ x ∈ s, ∀ a, AnalyticAt ℂ (f · a) x) (x₀ : s) :
    (RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _)).IsPrime := by
  have hk : ∀ P, P ∈ RingHom.ker (aeval (fun a (x : s) => f x a) : MvPolynomial ν ℂ →ₐ[ℂ] _) ↔
      ∀ x ∈ s, aeval (f x) P = 0 := fun P => by
    simp only [RingHom.mem_ker, funext_iff, complex_analytic_ne_zero_of_mvpoly_poly_lem, Subtype.forall, aeval_eq_eval, Pi.zero_apply]
  refine ⟨fun h => ?_, fun {P Q} h => or_iff_not_imp_left.2 fun hP => ?_⟩
  · simpa using (hk 1).1 (h.ge Submodule.mem_top) _ x₀.2
  rw [hk] at h hP ⊢
  push Not at hP
  obtain ⟨x₁, h0, h1⟩ := hP
  have matrix_linear_eq_lem_6810 : ∀ R : MvPolynomial ν ℂ, AnalyticOnNhd ℂ (fun x => aeval (f x) R) s := fun R x hx =>
    .aeval_mvPolynomial (hf x hx) R
  refine (matrix_linear_eq_lem_6810 Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc h0 ?_
  filter_upwards [(matrix_linear_eq_lem_6810 P x₁ h0).continuousAt.eventually_ne h1, ho.mem_nhds h0] with x h2 h3
  have := h x h3
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left h2
theorem matrix_lt_lem_146 (v Δ : complexAnalyticDef_90 g) (t : ℂ) : sym (v + t • Δ) = sym v + t • sym Δ := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Matrix.smul_apply]
  split_ifs <;> rfl
theorem core_arithmetic_eq_lem_4058 (Δ : complexAnalyticDef_90 g) : (sym Δ).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  split_ifs with a a' a'
  · cases le_antisymm a a'
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge a) a'
theorem mvpoly_poly_eq_zero_of_diff_deriv_lem {ι κ : Type} [Fintype ι] [Fintype κ] (n : (ι → ℂ) → κ → ℂ) {s : Set (ι → ℂ)} (ho : IsOpen s)
    (hn : ∀ u ∈ s, ∀ c, DifferentiableAt ℂ (n · c) u) {v : ι → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ s) {c : κ} (hc : n v c ≠ 0)
    (core_arithmetic_eq_lem_19028 : ∀ (Δ : ι → ℂ) (z : ℂ), (∀ c, deriv (fun t : ℂ => n (v + t • Δ) c) 0 = z * n v c) → Δ = 0) :
    ∃ j : Option ι → κ, ∀ P : MvPolynomial (Option ι) ℂ,
      (∀ u ∈ s, ∀ ζ, eval (fun o => exp ζ * n u (j o)) P = 0) → P = 0 := by
  have e := Fintype.equivFin (Option ι)
  have hΦ : Differentiable ℂ fun w : Fin _ → ℂ => v + fun p => w (e (some p)) := by fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hΦ.continuous) 0 (show v + 0 ∈ s by rwa [add_zero])
  have hd : ∀ w ∈ Metric.ball 0 r, DifferentiableAt ℂ
      (fun (w : Fin _ → ℂ) c => exp (w (e none)) * n (v + fun p => w (e (some p))) c) w := fun w hw =>
    differentiableAt_pi.2 fun c => DifferentiableAt.fun_mul (by fun_prop) (DifferentiableAt.comp (g := (n · c)) w (hn _ (hb hw) c) (hΦ w))
  obtain ⟨j, hj⟩ := matrix_linear_mem_lem_2128 _ _ _ r hr (fun w hw => (hd w hw).differentiableWithinAt)
    ((injective_iff_map_eq_zero _).2 fun ξ hξ => by
      have h1 := (hd 0 (Metric.mem_ball_self hr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).smul_const ξ) (by simp)
      rw [one_smul, hξ] at h1
      have h2 : ∀ c, deriv (fun t : ℂ => n (v + t • fun p => ξ (e (some p))) c) 0 = -ξ (e none) * n v c := fun c => by
        have h3 : HasDerivAt (fun t : ℂ => exp (t * ξ (e none)) * n (v + t • fun p => ξ (e (some p))) c) 0 0 :=
          hasDerivAt_pi.1 h1 c
        simpa [← mul_assoc, ← Complex.exp_add] using
          (((hasDerivAt_id (0 : ℂ)).mul_const (ξ (e none))).fun_neg.cexp.fun_mul h3).deriv
      have h3 := core_arithmetic_eq_lem_19028 _ _ h2
      funext i
      obtain ⟨o, rfl⟩ := e.surjective i
      cases o with
      | none => simpa [h3, hc] using h2 c
      | some p => exact congrFun h3 p)
  refine ⟨j ∘ e, fun P hP => rename_injective e e.injective ((hj _ fun w hw => ?_).trans (map_zero _).symm)⟩
  rw [eval_rename]
  exact hP _ (hb hw) _
theorem schemes_curves_exists_lem_146 {ν F : Type} [CommRing F] [Algebra ℂ F] {y : ν → F} {a a' : F} (h : a ∈ IsMvpolyPolySubmoduleIffPred6 ℂ y 1) (h' : a' ∈ IsMvpolyPolySubmoduleIffPred6 ℂ y 1) :
    a * a' ∈ IsMvpolyPolySubmoduleIffPred6 ℂ y 2 := matrix_linear_mem_lem_2190 (e := 1 + 1) le_rfl (SetLike.mul_mem_graded (A := IsMvpolyPolySubmoduleIffPred6 ℂ y) h h')

variable (core_arithmetic_iff_lem_726 : IsConvexLtPred)
include core_arithmetic_iff_lem_726
theorem det_eq_lem_60 (c : MatrixLinearNs1568 g M) (v : complexAnalyticDef_90 g) : sumDef_210 M c 1 v = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v) c := ((core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.2 M c v).2.1
theorem det_mem_lem_4 (e : Fin g → MatrixLinearNs1568 g M) (v : complexAnalyticDef_90 g) : tac_step_4 M e (sym v) = (of fun j a => sumDef_210 M (e a) (fun u => u j) v).det := by
  simp only [tac_step_4, fun c => ((core_arithmetic_iff_lem_726 g).2.2.2.2.2.2.2 M c v).2.2]

theorem complex_analytic_eq_lem_244 {x : complexAnalyticDef_90 g × ℂ} (hx : x.1 ∈ ConvexMeasureNs1340 g) (a) : AnalyticAt ℂ (polynomialRingsDef_766 M · a) x := by
  have h : ∀ (c : MatrixLinearNs1568 g M) F, ConvexMeasureDynNs F → AnalyticAt ℂ (fun x : complexAnalyticDef_90 g × ℂ => sumDef_210 M c F x.1) x := fun c F hF =>
    AnalyticAt.comp (f := Prod.fst) ((combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).matrix_linear_eq_lem_6810 F hF _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hx)) analyticAt_fst
  rcases a with c | e
  · simp only [polynomialRingsDef_766, Sum.elim_inl, ← det_eq_lem_60 core_arithmetic_iff_lem_726]
    exact analyticAt_snd.cexp'.fun_mul (h c 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726))
  · simp only [polynomialRingsDef_766, Sum.elim_inr, det_mem_lem_4 core_arithmetic_iff_lem_726, det_apply', of_apply]
    exact (analyticAt_snd.cexp'.fun_pow _).fun_mul (Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun i _ => h _ _ (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 _)))

theorem mvpoly_poly_prime_eq_lem_16 (x₀ : U g) : (RingHom.ker (aeval (Y g M) : MvPolynomial _ ℂ →ₐ[ℂ] _)).IsPrime := by
  have h1 := (core_arithmetic_iff_lem_726 g).2.2.2.2.2.1.isPreconnected.prod (isPreconnected_univ (α := ℂ))
  rw [Set.prod_univ] at h1
  have h2 := mvpoly_poly_prime_eq_lem_4 (polynomialRingsDef_766 M) ((core_arithmetic_iff_lem_726 g).2.2.2.2.1.preimage continuous_fst) h1 (fun x hx a => complex_analytic_eq_lem_244 core_arithmetic_iff_lem_726 hx a) x₀
  unfold Y
  exact h2

theorem mvpoly_poly_eq_zero_lem_268 (h : CoreArithmeticNs3170 g M b) {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ConvexMeasureNs1340 g) : ∃ j : Option (complexAnalyticDef_106 g) → MatrixLinearNs1568 g M,
    ∀ P : MvPolynomial (Option (complexAnalyticDef_106 g)) ℂ, aeval (Y g M ∘ Sum.inl ∘ j) P = 0 → P = 0 := by
  obtain ⟨T, hT, h4⟩ := h.base.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 ((h.base.card T hT).symm ▸ (by positivity : 0 < 4 ^ g))
  obtain ⟨j, hj⟩ := mvpoly_poly_eq_zero_of_diff_deriv_lem (fun u => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym u)) (core_arithmetic_iff_lem_726 g).2.2.2.2.1 (fun u hu c => by
    simp only [← det_eq_lem_60 core_arithmetic_iff_lem_726]
    exact ((combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).matrix_linear_eq_lem_6810 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 hu)).differentiableAt) core_arithmetic_eq_lem_15176 (Finset.prod_ne_zero_iff.1 h4 c hc)
    fun Δ s h2 => by
      simp only [matrix_lt_lem_146] at h2
      have h3 := h.base.core_arithmetic_eq_lem_19028 _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 core_arithmetic_eq_lem_15176) _ _ (core_arithmetic_eq_lem_4058 Δ) h2
      funext p
      simpa [sym, p.2] using congrFun (congrFun h3 p.1.1) p.1.2
  refine ⟨j, fun P hP => hj P fun u hu ζ => ?_⟩
  have := congrFun hP ⟨(u, ζ), hu⟩
  rw [complex_analytic_ne_zero_of_mvpoly_poly_lem] at this
  simpa only [Function.comp_apply, Y, polynomialRingsDef_766, Sum.elim_inl, Pi.zero_apply] using this

theorem mvpoly_poly_tot_deg_ne_zero_lem_36 (h : CoreArithmeticNs3170 g M b) (j : Option (complexAnalyticDef_106 g) → MatrixLinearNs1568 g M) (a) : ∃ P : MvPolynomial (Option (Option (complexAnalyticDef_106 g))) ℂ, P ≠ 0 ∧
    P.totalDegree ≤ b ∧ aeval (fun o : Option (Option (complexAnalyticDef_106 g)) => o.elim (Y g M a) (Y g M ∘ Sum.inl ∘ j)) P = 0 := by
  rcases a with c | e
  · obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.witt_subspace_eq_lem_578 fun o => o.elim c j
    refine ⟨map (algebraMap ℤ ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 p1,
      tot_deg_le_of_mvpoly_poly_lem_80 fun t ρ a a' => (congrArg _ (eval_map _ _ _)).trans_le (p2 t ρ a a'), funext fun x => ?_⟩
    rw [complex_analytic_ne_zero_of_mvpoly_poly_lem, eval_map, ← aeval_def]
    convert core_arithmetic_ne_zero_lem_70 _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl
  · obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h.PrimeStruct136 e j
    refine ⟨P, p1, p2, funext fun x => ?_⟩
    rw [complex_analytic_ne_zero_of_mvpoly_poly_lem]
    convert core_arithmetic_ne_zero_lem_70 _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 x.2) (exp x.1.2) using 3
    funext o
    cases o <;> rfl

theorem det_card_mem_of_submodule_matrix_lem (Z : Fin g → MatrixLinearNs1568 g M → ℂ) : (fun x : U g => exp x.1.2 ^ (g + 2) *
    (of fun i => ∑ d, Z i d • fun j => sumDef_210 M d (fun u => u j) x.1.1).det) ∈ IsMvpolyPolySubmoduleIffPred6 ℂ (Y g M) 1 := by
  convert sum_mem (t := Finset.univ) fun (e : Fin g → MatrixLinearNs1568 g M) _ =>
    Submodule.smul_mem _ (∏ i, Z i (e i)) (mvpoly_poly_tot_deg_exists_lem_22 (k := ℂ) (y := Y g M) (.inr e)) using 1
  funext x
  simp only [det_prod_eq_of_sum_lem_2, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, polynomialRingsDef_766, Sum.elim_inr, det_mem_lem_4 core_arithmetic_iff_lem_726,
    mul_left_comm]

variable (matrix_linear_mem_lem_244 : IsSumExistsPred40) (sum_eq_lem_1098 : IsDetNeZeroPred8) (hM : 0 < M) (hL : MatrixLinearNs1324 g M)
include matrix_linear_mem_lem_244 hM hL
theorem submodule_mem_lem_370 (k c) : (fun x : U g => exp x.1.2 * CoreArithmeticNs1748 M k c 1 x.1.1) ∈ IsMvpolyPolySubmoduleIffPred6 ℂ (Y g M) 1 := by
  obtain ⟨z, -, hz⟩ := matrix_linear_mem_lem_244 g M k c hM (dvd_trans (by norm_num) hL.2)
  convert sum_mem (t := Finset.univ) fun (d : MatrixLinearNs1568 g M) _ =>
    Submodule.smul_mem _ (z d) (mvpoly_poly_tot_deg_exists_lem_22 (k := ℂ) (y := Y g M) (.inl d)) using 1
  funext x
  simp only [hz 1 (combinatorics_graph_eq_lem_4232 core_arithmetic_iff_lem_726) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 x.2), Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Y, polynomialRingsDef_766,
    Sum.elim_inl, det_eq_lem_60 core_arithmetic_iff_lem_726, mul_left_comm]

include sum_eq_lem_1098
omit core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM in
theorem complex_analytic_ne_zero_lem_72 (x : U g) (i) : CoreArithmeticNs1748 M (complexAnalyticDef_42 i) 0 1 x.1.1 ≠ 0 := by
  simpa only [show complexAnalyticDef_42 (none : Option (Fin g)) = 0 from rfl, add_zero] using ((sum_eq_lem_1098 g M hL).2.2 _ x.2).1 i none 0

theorem complex_analytic_ne_zero_lem_54 (a) : MatrixLinearNs972 ℂ (Y g M) 2 fun x => absDef_232 M a x.1.1 := by
  classical
  have hT : ∀ x : U g, MatrixLinearNs2180 M x.1.1 ≠ 0 := fun x => complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x none
  have m0 : (fun x : U g => exp x.1.2 * MatrixLinearNs2180 M x.1.1) ∈ IsMvpolyPolySubmoduleIffPred6 ℂ (Y g M) 1 := submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL 0 0
  rcases a with c | ⟨c, i⟩ | ⟨k, c⟩
  · refine MatrixLinearNs972.mono ⟨_, m0, mvpoly_poly_coeff_mem_lem_72 fun x => mul_ne_zero (exp_ne_zero _) (hT x), ?_⟩ one_le_two
    convert mvpoly_poly_tot_deg_exists_lem_22 (k := ℂ) (y := Y g M) (.inl c) using 1
    funext x
    simp only [Pi.mul_apply, absDef_232, Y, polynomialRingsDef_766, Sum.elim_inl, det_eq_lem_60 core_arithmetic_iff_lem_726, mul_assoc, mul_div_cancel₀ _ (hT x)]
  · choose Z _ IsConvexMeasureExistsPred82 using fun i => matrix_linear_mem_lem_244 g M (complexAnalyticDef_42 (some i)) 0 hM (dvd_trans (by norm_num) hL.2)
    have key : ∀ x : U g, (of fun i => ∑ d, Z i d • fun j => sumDef_210 M d (fun u => u j) x.1.1) =
        diagonal (fun i => CoreArithmeticNs1748 M (complexAnalyticDef_42 (some i)) 0 1 x.1.1) * complexAnalyticDef_78 M x.1.1 := fun x => by
      ext i j
      simp only [of_apply, diagonal_mul, complexAnalyticDef_78, mul_div_cancel₀ _ (complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x _), IsConvexMeasureExistsPred82 i _ (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726 j) _ (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 x.2),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨_, schemes_curves_exists_lem_146 m0 (det_card_mem_of_submodule_matrix_lem core_arithmetic_iff_lem_726 Z), mvpoly_poly_coeff_mem_lem_72 fun x => mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hT x))
      (mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) ?_), ?_⟩
    · rw [key, det_mul, det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x _) ((sum_eq_lem_1098 g M hL).2.2 _ x.2).2.1
    convert schemes_curves_exists_lem_146 (submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL (complexAnalyticDef_42 (some i)) 0)
      (det_card_mem_of_submodule_matrix_lem core_arithmetic_iff_lem_726 (Function.update Z i (Pi.single c 1))) using 1
    funext x
    obtain ⟨w, hw⟩ : ∃ w : MatrixLinearNs1568 g M → Fin g → ℂ, ∀ d, (fun j => sumDef_210 M d (fun u => u j) x.1.1) = w d := ⟨_, fun _ => rfl⟩
    have h1 : sumDef_210 M c (complexAnalyticDef_140 M x.1.1 i) x.1.1 = (w c ᵥ* (complexAnalyticDef_78 M x.1.1)⁻¹) i := by
      rw [← hw, show complexAnalyticDef_140 M x.1.1 i = fun u => ∑ j, (complexAnalyticDef_78 M x.1.1)⁻¹ j i * u j from
        _root_.funext fun u => by simp only [complexAnalyticDef_140, vecMul, dotProduct, mul_comm],
        (combinatorics_graph_eq_lem_1808 core_arithmetic_iff_lem_726 M c).core_arithmetic_prop_lem_8 core_arithmetic_iff_lem_726 (combinatorics_graph_mem_lem_242 core_arithmetic_iff_lem_726 x.2) _ _ (combinatorics_graph_eq_lem_370 core_arithmetic_iff_lem_726)]
      simp only [vecMul, dotProduct, mul_comm]
    have linear_recurrence_eq_lem_486 := key x
    simp only [hw] at linear_recurrence_eq_lem_486
    have h2 : (of fun i' => ∑ d, Function.update Z i (Pi.single c 1) i' d • w d) = (of fun i => ∑ d, Z i d • w d).updateRow i
        (∑ l, ((w c ᵥ* (complexAnalyticDef_78 M x.1.1)⁻¹) l / CoreArithmeticNs1748 M (complexAnalyticDef_42 (some l)) 0 1 x.1.1) • (of fun i => ∑ d, Z i d • w d) l) := by
      ext i' j
      by_cases h : i' = i
      · have := congrFun (vecMul_vecMul (w c) (complexAnalyticDef_78 M x.1.1)⁻¹ (complexAnalyticDef_78 M x.1.1)) j
        rw [nonsing_inv_mul _ (((sum_eq_lem_1098 g M hL).2.2 _ x.2).2.1).isUnit, vecMul_one] at this
        rw [h, updateRow_self, linear_recurrence_eq_lem_486]
        simp only [of_apply, Function.update_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagonal_mul, ← mul_assoc,
          div_mul_cancel₀ _ (complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x _)]
        exact Eq.trans (by simp [Pi.single_apply]) this.symm
      · rw [updateRow_ne h]
        simp only [of_apply, Function.update_of_ne h]
    have h3 := hT x
    have h4 := complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x (some i)
    simp only [Pi.mul_apply, absDef_232, hw, h1, h2, det_updateRow_sum, smul_eq_mul]
    field_simp
  · have h1 := fun x : U g => ((sum_eq_lem_1098 g M hL).2.2 _ x.2).1 k.1 k.2 fun i => c i
    refine MatrixLinearNs972.mono ⟨_, submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL _ _, mvpoly_poly_coeff_mem_lem_72 fun x => mul_ne_zero (exp_ne_zero _) (h1 x), ?_⟩ one_le_two
    convert m0 using 1
    funext x
    simp only [Pi.mul_apply, absDef_232, mul_assoc, mul_div_cancel₀ _ (h1 x)]

theorem complex_analytic_eq_lem_800 (p : complexAnalyticDef_106 g) : MatrixLinearNs972 ℂ (Y g M) 2 fun x => ex (x.1.1 p + IsSuppAbsLePred M x.1.1 p) := by
  refine ⟨_, schemes_curves_exists_lem_146 (submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL (complexAnalyticDef_42 (some p.1.1)) 0) (submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL (complexAnalyticDef_42 (some p.1.2)) 0),
    mul_mem (mvpoly_poly_coeff_mem_lem_72 fun x => mul_ne_zero (exp_ne_zero _) (complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x _))
      (mvpoly_poly_coeff_mem_lem_72 fun x => mul_ne_zero (exp_ne_zero _) (complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x _)), ?_⟩
  convert schemes_curves_exists_lem_146 (submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL (complexAnalyticDef_42 (some p.1.1) + complexAnalyticDef_42 (some p.1.2)) 0)
    (submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 hM hL 0 0) using 1
  funext x
  have h1 := complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x (some p.1.1)
  have h2 := complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL x (some p.1.2)
  simp only [Pi.mul_apply, ((sum_eq_lem_1098 g M hL).2.2 _ x.2).2.2.2 p, P.MatrixLinearNs2180]
  field_simp

omit core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 hM hL in
theorem abs_eq_lem_1450 : IsComplexAnalyticEqPred176 := by
  rintro core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 g M b h f f' ⟨P, p1, p2⟩ ⟨P', p1', p2'⟩ h0
  rcases (ConvexMeasureNs1340 g).eq_empty_or_nonempty with hR | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp, by simp [hR]⟩
  have hL : MatrixLinearNs1324 g M := ⟨h.low, dvd_trans (by norm_num) h.dvd⟩
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) h.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨j, hj⟩ := mvpoly_poly_eq_zero_lem_268 core_arithmetic_iff_lem_726 h hv₀
  have q := complex_analytic_ne_zero_lem_54 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 h.nat_deg_exists_lem_2 hL
  have witt_subspace_eq_lem_336 := (MatrixLinearNs972.witt_subspace_eq_of_mvpoly_poly_lem q p1).core_arithmetic_eq_lem_300 (MatrixLinearNs972.witt_subspace_eq_of_mvpoly_poly_lem q p1') (z := fun x => f x.1.1 / f' x.1.1)
    (mvpoly_poly_coeff_mem_lem_72 fun x => by rw [complex_analytic_ne_zero_of_mvpoly_poly_lem, ← p2' _ x.2]; exact h0 _ x.2)
    (funext fun x => by rw [Pi.mul_apply, complex_analytic_ne_zero_of_mvpoly_poly_lem, complex_analytic_ne_zero_of_mvpoly_poly_lem, ← p2 _ x.2, ← p2' _ x.2, mul_div_cancel₀ _ (h0 _ x.2)])
  obtain ⟨Q, r1, r2, matrix_linear_le_lem_238⟩ := mvpoly_poly_tot_deg_ne_zero_lem_24 (submodule_mem_lem_284 (mvpoly_poly_prime_eq_lem_16 core_arithmetic_iff_lem_726 ⟨(v₀, 0), hv₀⟩) (Sum.inl ∘ j) hj hb (mvpoly_poly_tot_deg_ne_zero_lem_36 core_arithmetic_iff_lem_726 h j))
    (Fintype.card_option (α := Option (complexAnalyticDef_106 g))) (e := b * (Fintype.card (MatrixLinearNs996 g M) * 2) + b * (Fintype.card (MatrixLinearNs996 g M) * 2) + 2)
    (z := fun o => o.elim (fun x => exp x.1.2 * MatrixLinearNs2180 M x.1.1) fun o => o.elim (fun x => f x.1.1 / f' x.1.1)
      fun p x => ex (x.1.1 p + IsSuppAbsLePred M x.1.1 p)) (by
      rintro (_ | _ | p)
      · exact MatrixLinearNs972.mono (e := 1) ⟨1, matrix_linear_mem_lem_2190 zero_le_one (SetLike.one_mem_graded _), one_mem _,
          by rw [one_mul]; exact submodule_mem_lem_370 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 h.nat_deg_exists_lem_2 hL 0 0⟩ (by omega)
      · exact witt_subspace_eq_lem_336.mono (by omega)
      · exact (complex_analytic_eq_lem_800 core_arithmetic_iff_lem_726 matrix_linear_mem_lem_244 sum_eq_lem_1098 h.nat_deg_exists_lem_2 hL p).mono (by omega))
  refine ⟨(optionEquivLeft ℂ _ Q).leadingCoeff, by simpa using r1,
    (totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans (r2.trans (matrix_linear_prop_of_surj_lem_4 h.matrix_linear_mem_of_mvpoly_poly_lem_134 ?_)), fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · have a1 : Fintype.card (MatrixLinearNs1568 g M) ≤ b := by simpa [two_mul] using h.le.2
    have a2 := h.core_arithmetic_le_lem_1050
    have a3 : ∀ j, Le (j + 1) b (Fintype.card (complexAnalyticDef_106 g)) := fun j =>
      ((Le.coreArithmeticDef_56 a2).mul (Le.coreArithmeticDef_56 a2)).core_arithmetic_le_lem_78 ((Fintype.card_subtype_le _).trans (by simp))
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_option, Fintype.card_fun (α := Fin g), Fintype.card_fin]
    generalize Fintype.card (MatrixLinearNs1568 g M) = m at a1
    generalize Fintype.card (complexAnalyticDef_106 g) = n at a3
    repeat' first
      | exact Le.coreArithmeticDef_56 a1 | exact Le.coreArithmeticDef_56 a2 | exact Le.coreArithmeticDef_56 le_rfl | exact a3 _ | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add
      | apply Le.mul | apply Le.pow
  · have hT : MatrixLinearNs2180 M v ≠ 0 := complex_analytic_ne_zero_lem_72 sum_eq_lem_1098 hL ⟨(v, 0), core_arithmetic_eq_lem_15176⟩ none
    have : (optionEquivLeft ℂ _ Q).map (eval fun o : Option (complexAnalyticDef_106 g) => o.elim (f v / f' v) fun p => ex (v p + IsSuppAbsLePred M v p)) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t ht => ?_)
      have := congrFun matrix_linear_le_lem_238 ⟨(v, log (t / MatrixLinearNs2180 M v)), core_arithmetic_eq_lem_15176⟩
      rw [complex_analytic_ne_zero_of_mvpoly_poly_lem] at this
      refine (optionEquivLeft_elim_eval _ _ _ _ _).symm.trans (Eq.trans ?_ this)
      congr 2
      funext o
      rcases o with _ | _ | p
      · exact ((congrArg (· * MatrixLinearNs2180 M v) (exp_log (div_ne_zero ht hT))).trans (div_mul_cancel₀ _ hT)).symm
      · rfl
      · rfl
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, this, Polynomial.coeff_zero]

end CoreArithmeticNs1418.MatrixLinearNs1976
