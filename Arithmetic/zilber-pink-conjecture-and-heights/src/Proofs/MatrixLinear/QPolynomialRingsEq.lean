import Proofs.ComplexAnalytic.QArtinGaloisNs2824

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.Q
open Filter Topology Polynomial

variable {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ}

def polynomial_rings_eq_lem_1228 (K : Subfield ℂ) (a : d → ℂ) : Subfield ℂ where
  toSubring := (IsSqrtPrimeLePred K a).map (Pi.evalRingHom (fun _ => ℂ) a)
  inv_mem' := by
    rintro _ ⟨ψ, h, rfl⟩
    by_cases h0 : ψ a = 0
    · exact ⟨0, (IsSqrtPrimeLePred K a).zero_mem, by simp [h0]⟩
    · exact ⟨_, core_arithmetic_mem_lem_1158 h h0, rfl⟩

theorem finrank_exists_of_card_abs_lem {ι : Type} (s : Finset ι) (l : Module.Dual (polynomial_rings_eq_lem_1228 K a) ℂ) (c : ι → ℂ) (f : ι → (d → ℂ) → ℂ)
    (hf : ∀ i, f i ∈ IsSqrtPrimeLePred K a) : (l (∑ i ∈ s, c i * f i a) : ℂ) = ∑ i ∈ s, (l (c i) : ℂ) * f i a := by
  have : ∀ i, c i * f i a = (⟨f i a, f i, hf i, rfl⟩ : polynomial_rings_eq_lem_1228 K a) • c i := fun i => mul_comm _ _
  simp only [this, map_sum, map_smul, smul_eq_mul]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem matrix_deriv_sum_le_lem [DecidableEq d] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (L : (d → ℂ) →L[ℂ] E) (z : d → ℂ) :
    L z = ∑ i, z i • L (Pi.single i 1) := by
  simp only [← map_smul, ← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_mem_lem_462 {ι : Type} (s : Finset ι) {f : ι → (d → ℂ) → ℂ} (h : ∀ i, f i ∈ IsSqrtPrimeLePred K a) :
    (fun w => ∑ i ∈ s, f i w) ∈ IsSqrtPrimeLePred K a :=
  complex_analytic_mem_lem_76 (sum_mem (t := s) fun i _ => h i) (Eventually.of_forall fun _ => Finset.sum_apply _ _ _)

theorem norm_exists_lem_66 {f g : (d → ℂ) → ℂ} (h : f ∈ IsSqrtPrimeLePred K a) (k : g ∈ IsSqrtPrimeLePred K a) : (fun w => f w * g w) ∈ IsSqrtPrimeLePred K a := mul_mem h k

theorem matrix_linear_eventually_lem_32 {f g : (d → ℂ) → ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (h : ∀ᶠ w in 𝓝 a, f w = 0 ∨ g w = 0) : (∀ᶠ w in 𝓝 a, f w = 0) ∨ ∀ᶠ w in 𝓝 a, g w = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  rw [or_iff_not_imp_left]
  intro k
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ((not_eventually.1 k).and_eventually (Metric.ball_mem_nhds a hr)).exists
  refine mem_of_superset (Metric.ball_mem_nhds a hr) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun y hy => (hb y hy).2.1) (convex_ball a r).isPreconnected core_arithmetic_le_lem_5742 ?_)
  filter_upwards [(hb x core_arithmetic_le_lem_5742).1.continuousAt.eventually_ne x1, Metric.isOpen_ball.mem_nhds core_arithmetic_le_lem_5742] with y core_arithmetic_le_lem_1694 y2
  exact (hb y y2).2.2.resolve_left core_arithmetic_le_lem_1694

theorem deriv_sum_mem_of_diff_lem {n : Type} (s : Finset n) {u f : n → (d → ℂ) → ℂ} {φ : (d → ℂ) → ℂ} {w : d → ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℂ (u i) w) (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) w)
    (e : ∀ᶠ y in 𝓝 w, φ y = ∑ i ∈ s, u i y * f i y) (z : d → ℂ) :
    fderiv ℂ φ w z = ∑ i ∈ s, (u i w * fderiv ℂ (f i) w z + f i w * fderiv ℂ (u i) w z) := by
  rw [EventuallyEq.fderiv_eq e, (HasFDerivAt.fun_sum fun i hi =>
    (hu i hi).hasFDerivAt.fun_mul (hf i hi).hasFDerivAt).fderiv]
  simp

section
variable {ι : Type} (ξ : ι → (d → ℂ) → d → ℂ)
def coreArithmeticDef_1572 (I : List ι) (φ : (d → ℂ) → ℂ) : (d → ℂ) → ℂ := I.foldr (fun l ψ w => fderiv ℂ ψ w (ξ l w)) φ

variable {ξ}
theorem matrix_linear_prop_lem_184 (hξ : ∀ l i, (fun w => ξ l w i) ∈ IsSqrtPrimeLePred K a) {φ : (d → ℂ) → ℂ} (h : AnalyticAt ℂ φ a) (I : List ι) :
    AnalyticAt ℂ (coreArithmeticDef_1572 ξ I φ) a := by
  classical
  induction I with
  | nil => exact h
  | cons l I ih =>
    refine (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hξ l i).1.fun_mul
      (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : d → ℂ)).analyticAt _).comp ih.fderiv)).congr
      (Eventually.of_forall fun w => ?_)
    exact (matrix_deriv_sum_le_lem (fderiv ℂ (coreArithmeticDef_1572 ξ I φ) w) (ξ l w)).symm

theorem matrix_linear_mem_lem_1140 (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ IsSqrtPrimeLePred K a) {φ : (d → ℂ) → ℂ}
    (h : φ ∈ IsSqrtPrimeLePred K a) (I : List ι) : coreArithmeticDef_1572 ξ I φ ∈ IsSqrtPrimeLePred K a := by
  classical
  induction I with
  | nil => exact h
  | cons l I ih =>
    refine complex_analytic_mem_lem_76 (sum_mem_lem_462 Finset.univ fun i => norm_exists_lem_66 (hξ l i) (deriv_mem_lem_40 ha ih i)) (Eventually.of_forall fun w => ?_)
    exact (matrix_deriv_sum_le_lem (fderiv ℂ (coreArithmeticDef_1572 ξ I φ) w) (ξ l w)).symm

theorem matrix_linear_eq_of_submodule_lem_96 (hξ : ∀ l i, (fun w => ξ l w i) ∈ IsSqrtPrimeLePred K a) {n : Type} (s : Finset n) {u f : n → (d → ℂ) → ℂ}
    {φ : (d → ℂ) → ℂ} (hu : ∀ i, AnalyticAt ℂ (u i) a) (hf : ∀ i, AnalyticAt ℂ (f i) a)
    (h0 : ∀ i l, ∀ᶠ w in 𝓝 a, fderiv ℂ (u i) w (ξ l w) = 0) (e : ∀ᶠ y in 𝓝 a, φ y = ∑ i ∈ s, u i y * f i y)
    (I : List ι) : ∀ᶠ y in 𝓝 a, coreArithmeticDef_1572 ξ I φ y = ∑ i ∈ s, u i y * coreArithmeticDef_1572 ξ I (f i) y := by
  induction I with
  | nil => exact e
  | cons l I ih =>
    filter_upwards [ih.eventually_nhds, (eventually_all_finset s).2 fun i _ => (hu i).eventually_analyticAt,
      (eventually_all_finset s).2 fun i _ => (matrix_linear_prop_lem_184 hξ (hf i) I).eventually_analyticAt,
      (eventually_all_finset s).2 fun i _ => h0 i l] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
    refine (deriv_sum_mem_of_diff_lem s (fun i hi => (linear_recurrence_eq_lem_500 i hi).differentiableAt) (fun i hi => (linear_recurrence_eq_lem_320 i hi).differentiableAt) linear_recurrence_eq_lem_486 _).trans
      (Finset.sum_congr rfl fun i hi => ?_)
    rw [linear_recurrence_eq_lem_844 i hi, mul_zero, add_zero]
    rfl

theorem matrix_linear_eq_lem_8932 (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ IsSqrtPrimeLePred K a)
    (hC : ∀ ψ ∈ IsSqrtPrimeLePred K a, (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) {n : Type} (m : n → (d → ℂ) → ℂ)
    (hm : ∀ i, m i ∈ IsSqrtPrimeLePred K a) (hi : LinearIndependent K fun i => m i a) (s : Finset n) :
    ∀ μ : n → (d → ℂ) → ℂ, (∀ i, μ i ∈ IsSqrtPrimeLePred K a) → (∀ I, ∑ i ∈ s, μ i a * coreArithmeticDef_1572 ξ I (m i) a = 0) → ∀ i ∈ s, μ i a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro μ hμ h
    simp only [Finset.sum_insert hj] at h
    suffices h0 : μ j a = 0 by
      simp only [h0, zero_mul, zero_add] at h
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [h0, ih μ hμ h i hi]
    by_contra h0
    obtain ⟨ν, hν, h1⟩ : ∃ ν : n → (d → ℂ) → ℂ, (∀ i, ν i ∈ IsSqrtPrimeLePred K a) ∧
        ∀ I, coreArithmeticDef_1572 ξ I (m j) a - ∑ i ∈ s, ν i a * coreArithmeticDef_1572 ξ I (m i) a = 0 := by
      refine ⟨_, fun i => norm_exists_lem_66 (neg_mem (core_arithmetic_mem_lem_1158 (hμ j) h0)) (hμ i), fun I => ?_⟩
      simp only [Pi.neg_apply, mul_assoc, ← Finset.mul_sum]
      field_simp
      linear_combination h I
    have h2 : ∀ i ∈ s, ν i a ∈ K := fun i hi => hC _ (hν i) fun l => ih (fun i => coreArithmeticDef_1572 ξ [l] (ν i))
      (fun i => matrix_linear_mem_lem_1140 ha hξ (hν i) _) (fun I => by
        have k := val_iff_lem_474 ha (sub_mem (matrix_linear_mem_lem_1140 ha hξ (hm j) I)
          (sum_mem_lem_462 s fun i => norm_exists_lem_66 (hν i) (matrix_linear_mem_lem_1140 ha hξ (hm i) I))) (h1 I)
        have linear_recurrence_eq_lem_500 := deriv_sum_mem_of_diff_lem s (fun i _ => (hν i).1.differentiableAt)
          (fun i _ => (matrix_linear_mem_lem_1140 ha hξ (hm i) I).1.differentiableAt) (k.mono fun y hy => sub_eq_zero.1 hy) (ξ l a)
        have linear_recurrence_eq_lem_320 : fderiv ℂ (coreArithmeticDef_1572 ξ I (m j)) a (ξ l a) - ∑ i ∈ s, ν i a * fderiv ℂ (coreArithmeticDef_1572 ξ I (m i)) a (ξ l a) = 0 :=
          h1 (l :: I)
        rw [linear_recurrence_eq_lem_500, Finset.sum_add_distrib, add_sub_cancel_left] at linear_recurrence_eq_lem_320
        rw [← linear_recurrence_eq_lem_320]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _) i hi
    refine hi.notMem_span_image (s := s) hj ?_
    have e : m j a = ∑ i ∈ s, ν i a * m i a := sub_eq_zero.1 (h1 [])
    rw [e]
    exact sum_mem fun i hi => Submodule.smul_mem _ (⟨_, h2 i hi⟩ : K) (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem mvpoly_poly_cont_eq_lem_6 (P : Polynomial (MvPolynomial d ℂ)) {ψ : (d → ℂ) → ℂ} (h : AnalyticAt ℂ ψ a) :
    AnalyticAt ℂ (fun w => ev P w (ψ w)) a := by
  simp only [ev, eval_map, eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (AnalyticOnNhd.eval_mvPolynomial _ a trivial).fun_mul (h.fun_pow i)

theorem matrix_linear_eventually_of_deriv_lem (ha : AlgebraicIndependent K a) (hξ : ∀ l i, (fun w => ξ l w i) ∈ IsSqrtPrimeLePred K a)
    (hC : ∀ ψ ∈ IsSqrtPrimeLePred K a, (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) {ψ : (d → ℂ) → ℂ} (h1 : ψ ∈ IsSqrtPrimeLePred ⊤ a)
    (h2 : ∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) : ∀ᶠ w in 𝓝 a, ψ w = ψ a := by
  obtain ⟨h1, P, P0, -, hP⟩ := h1
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P P0 (MvPolynomial.C (ψ a))
  have hu : AnalyticAt ℂ (fun w => ψ a - ψ w) a := analyticAt_const.sub h1
  rcases matrix_linear_eventually_lem_32 hu (mvpoly_poly_cont_eq_lem_6 R h1) (hP.mono fun w k => by
    rw [e] at k
    simp only [ev, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eval_mul, eval_pow,
      eval_sub, eval_X, eval_C, MvPolynomial.eval_C, mul_eq_zero] at k
    exact k.imp_left fun k => by linear_combination -eq_zero_of_pow_eq_zero k) with k | k
  · exact k.mono fun w k => (sub_eq_zero.1 k).symm
  refine absurd (dvd_iff_isRoot.2 ?_) hR
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := R) (a := MvPolynomial.C (ψ a))
  rw [IsRoot.def]
  generalize R.eval (MvPolynomial.C (ψ a)) = q at hS
  let m : (d →₀ ℕ) → (d → ℂ) → ℂ := fun α w => MvPolynomial.aeval w (MvPolynomial.monomial α (1 : K))
  have hm : ∀ α, m α ∈ IsSqrtPrimeLePred K a := fun α => mvpoly_poly_mem_lem_30 _
  have z : ∀ I, ∑ α ∈ q.support, q.coeff α * coreArithmeticDef_1572 ξ I (m α) a = 0 := fun I => by
    have a1 := matrix_linear_eq_of_submodule_lem_96 hξ q.support (φ := fun w => MvPolynomial.eval w q) (u := fun α _ => q.coeff α) (f := m)
      (fun _ => analyticAt_const) (fun α => (hm α).1) (fun _ _ => Eventually.of_forall fun w => by simp)
      (Eventually.of_forall fun w => by simp [m, MvPolynomial.eval_eq', MvPolynomial.aeval_monomial]) I
    have a2 := matrix_linear_eq_of_submodule_lem_96 hξ (Finset.univ : Finset Unit) (φ := fun w => MvPolynomial.eval w q)
      (u := fun _ w => ψ a - ψ w) (f := fun _ w => ev S w (ψ w)) (fun _ => hu) (fun _ => mvpoly_poly_cont_eq_lem_6 S h1)
      (fun _ l => (h2 l).mono fun w k => by simp [fderiv_const_sub, k]) (k.mono fun w k => by
        have := congrArg (fun T => ev T w (ψ w)) hS
        simp only [ev, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X, eval_C,
          MvPolynomial.eval_C, Finset.univ_unique, Finset.sum_singleton] at this k ⊢
        linear_combination k - this) I
    rw [← a1.self_of_nhds, a2.self_of_nhds]
    simp
  ext α
  by_cases hα : α ∈ q.support
  swap
  · exact MvPolynomial.notMem_support_iff.1 hα
  refine (Module.forall_dual_apply_eq_zero_iff (polynomial_rings_eq_lem_1228 K a) _).1 fun l => ?_
  choose μ hμ h_step_hyp_23602 using fun β => (l (q.coeff β)).2
  have h_step_hyp_48342 : ∀ β, μ β a = l (q.coeff β) := h_step_hyp_23602
  refine Subtype.ext ((h_step_hyp_48342 α).symm.trans (matrix_linear_eq_lem_8932 ha hξ hC m hm ?_ q.support μ hμ (fun I => ?_) α hα))
  · simpa [Function.comp_def, m] using (MvPolynomial.basisMonomials d K).linearIndependent.map'
      (MvPolynomial.aeval a).toLinearMap (LinearMap.ker_eq_bot.2 ha)
  · simp only [h_step_hyp_48342]
    rw [← finrank_exists_of_card_abs_lem _ l _ _ fun β => matrix_linear_mem_lem_1140 ha hξ (hm β) I, z, map_zero]
    rfl
end

theorem lin_indep_sum_eventually_lem {n : Type} [Fintype n] (ha : AlgebraicIndependent K a) (ω : d → (d → ℂ) → n → n → ℂ)
    (h : ∀ i p q, (fun w => ω i w p q) ∈ IsSqrtPrimeLePred K a) : ∃ (s : Finset d) (μ : d → s → (d → ℂ) → ℂ),
      (∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) ∧
      ∀ i k, μ i k ∈ IsSqrtPrimeLePred K a := by
  obtain ⟨t, -, -, t1, t2⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℂ fun i => ω i a) (Set.subset_univ _)
  lift t to Finset d using t.toFinite
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (polynomial_rings_eq_lem_1228 K a) (one_ne_zero (α := ℂ))
  have : ∀ i, ∃ c : t → ℂ, ∑ k, c k • ω k.1 a = ω i a := fun i => by
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 ?_
    have := t1 ⟨i, trivial, rfl⟩
    rwa [Set.image_eq_range] at this
  choose c hc using this
  choose μ hμ h_step_hyp_23602 using fun i k => (l (c i k)).2
  have h_step_hyp_48342 : ∀ i k, μ i k a = l (c i k) := h_step_hyp_23602
  refine ⟨t, μ, Eventually.and ?_ (eventually_all.2 fun i => ?_), hμ⟩
  · have matrix_linear_le_lem_368 : ContinuousAt (fun w (k : t) => ω k.1 w) a := continuousAt_pi.2 fun k => continuousAt_pi.2 fun p =>
      continuousAt_pi.2 fun q => (h k p q).1.continuousAt
    exact matrix_linear_le_lem_368.eventually (LinearIndependent.eventually t2)
  · simp only [funext_iff, eventually_all, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    intro p q
    refine (val_iff_lem_474 ha (sub_mem (h i p q) (sum_mem_lem_462 Finset.univ fun k : t => norm_exists_lem_66 (hμ i k) (h k p q))) ?_).mono
      fun w k => sub_eq_zero.1 k
    have e1 := finrank_exists_of_card_abs_lem Finset.univ l (c i) _ fun k : t => h k p q
    have e2 := finrank_exists_of_card_abs_lem (Finset.univ : Finset Unit) l (fun _ => 1) _ fun _ => h i p q
    have matrix_linear_eq_lem_9940 := congrFun (congrFun (hc i) p) q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at matrix_linear_eq_lem_9940
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hl, OneMemClass.coe_one] at e2
    simp only [Pi.sub_apply, h_step_hyp_48342, ← e1, matrix_linear_eq_lem_9940, e2, sub_self]

theorem coeff_mem_lem_56 {V : Type} [AddCommGroup V] [Module ℂ V] {ω : d → V} {s : Finset d} {μ : d → s → ℂ}
    (h : LinearIndependent ℂ (fun k : s => ω k.1) ∧ ∀ i, ω i = ∑ k, μ i k • ω k.1) {z : d → ℂ}
    (hz : ∑ i, z i • ω i = 0) (k : s) : ∑ i, z i * μ i k = 0 := by
  refine Fintype.linearIndependent_iff.1 h.1 (fun k => ∑ i, z i * μ i k) ?_ k
  rw [← hz, Finset.sum_congr rfl fun i _ => congrArg (z i • ·) (h.2 i)]
  simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem matrix_linear_subset_of_closed_lem_2 [DecidableEq d] {V ι : Type} [AddCommGroup V] [Module ℂ V] (ha : AlgebraicIndependent K a)
    (D : ι → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (ω : d → (d → ℂ) → V) (s : Finset d)
    (μ : d → s → (d → ℂ) → ℂ)
    (h : ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hμ : ∀ i k, μ i k ∈ IsSqrtPrimeLePred K a) (hD : ∀ j, ∑ i, D j (a i) • ω i a = 0) {ψ : (d → ℂ) → ℂ} (h1 : ψ ∈ IsSqrtPrimeLePred ⊤ a)
    (h2 : ∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → fderiv ℂ ψ w z = 0) : ∀ᶠ w in 𝓝 a, ψ w = ψ a := by
  have s1 : ∀ i j : d, (fun _ => (Pi.single i 1 : d → ℂ) j) ∈ IsSqrtPrimeLePred K a := fun i j => val_iff_lem_142 (by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem K, zero_mem K])
  refine matrix_linear_eventually_of_deriv_lem (ξ := fun i w => Pi.single i 1 - ∑ k, μ i k w • (Pi.single k.1 1 : d → ℂ)) ha (fun i j => ?_)
    (fun φ hφ k => (hK _).2 fun j => ?_) h1 fun i => ?_
  · exact complex_analytic_mem_lem_76 (sub_mem (s1 i j) (sum_mem_lem_462 Finset.univ fun k : s => norm_exists_lem_66 (hμ i k) (s1 k j)))
      (Eventually.of_forall fun w => by simp [Finset.sum_apply])
  · rw [deriv_eq_lem_148 ha hφ (D j) fun t ht => (hK t).1 ht j, matrix_deriv_sum_le_lem]
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at k
    rw [Finset.sum_congr rfl fun i _ => congrArg (D j (a i) • ·) (k i)]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, coeff_mem_lem_56 h.self_of_nhds (hD j), zero_smul, Finset.sum_const_zero]
  · filter_upwards [h, h2] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine linear_recurrence_eq_lem_500 _ ?_
    rw [← Fintype.linearCombination_apply ℂ fun i => ω i w]
    simp only [map_sub, map_sum, map_smul, Fintype.linearCombination_apply_single, one_smul, ← linear_recurrence_eq_lem_486.2 i, sub_self]

theorem poly_tendsto_coeff_le_lem {n : Type} [Fintype n] [DecidableEq n] {G : (d → ℂ) → Matrix n n ℂ}
    (h : ∀ p q, (fun w => G w p q) ∈ IsSqrtPrimeLePred K a) :
    (fun w => (G w).det) ∈ IsSqrtPrimeLePred K a ∧ ((G a).det ≠ 0 → ∀ p q, (fun w => (G w)⁻¹ p q) ∈ IsSqrtPrimeLePred K a) := by
  let H : Matrix n n (IsSqrtPrimeLePred K a) := Matrix.of fun p q => ⟨_, h p q⟩
  let e : (d → ℂ) → IsSqrtPrimeLePred K a →+* ℂ := fun w => (Pi.evalRingHom (fun _ => ℂ) w).comp (IsSqrtPrimeLePred K a).subtype
  have h1 : (fun w => (G w).det) ∈ IsSqrtPrimeLePred K a := complex_analytic_mem_lem_76 H.det.2 (Eventually.of_forall fun w => (e w).map_det H)
  refine ⟨h1, fun h0 p q => complex_analytic_mem_lem_76 (norm_exists_lem_66 (core_arithmetic_mem_lem_1158 h1 h0) (H.adjugate p q).2) (Eventually.of_forall fun w => ?_)⟩
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e w).map_adjugate H) p) q)

theorem matrix_linear_prop_of_diff_lin_indep_lem_2 [DecidableEq d] {V : Type} [Ring V] [Algebra ℂ V] (ω : d → (d → ℂ) → V) (s : Finset d)
    (μ : d → s → (d → ℂ) → ℂ) (h1 : ∀ (l : Module.Dual ℂ V) i, (fun w => l (ω i w)) ∈ IsSqrtPrimeLePred ⊤ a)
    (h2 : ∀ᶠ w in 𝓝 a, ∀ (l : Module.Dual ℂ V) i, DifferentiableAt ℂ (fun w => l (ω i w)) w ∧ ∀ j,
      fderiv ℂ (fun w => l (ω j w)) w (Pi.single i 1) - fderiv ℂ (fun w => l (ω i w)) w (Pi.single j 1) =
        l (ω i w * ω j w - ω j w * ω i w))
    (h : ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w)
    (hμ : ∀ i k, AnalyticAt ℂ (μ i k) a)
    (hD : ∀ ψ ∈ IsSqrtPrimeLePred ⊤ a, (∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a)
    (ν : Module.Dual ℂ V) (hν : ∀ i, ν (ω i a) = 0) : ∀ᶠ w in 𝓝 a, ∀ i, ν (ω i w) = 0 := by
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ᶠ w in 𝓝 a, ∀ z, ∑ i, z i • ω i w = 0 → ∀ l : Module.Dual ℂ V, (∀ k : s, l (ω k.1 w) = 0) →
      ∀ j, fderiv ℂ (fun w => l (ω j w)) w z = 0 := by
    filter_upwards [h2, h.eventually_nhds, eventually_all.2 fun i => eventually_all.2 fun k =>
      (hμ i k).eventually_analyticAt] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 z hz l hl j
    have e1 : ∀ i, fderiv ℂ (fun w => l (ω j w)) w (Pi.single i 1) = l (ω i w * ω j w - ω j w * ω i w) +
        ∑ k : s, μ i k w * fderiv ℂ (fun w => l (ω k.1 w)) w (Pi.single j 1) := fun i => by
      have := deriv_sum_mem_of_diff_lem Finset.univ (φ := fun w => l (ω i w)) (fun k _ => (linear_recurrence_eq_lem_320 i k).differentiableAt)
        (fun (k : s) _ => (linear_recurrence_eq_lem_486 l k).1) (linear_recurrence_eq_lem_500.mono fun y hy => by rw [hy.2 i]; simp) (Pi.single j 1)
      simp only [hl, zero_mul, add_zero] at this
      rw [← this, ← (linear_recurrence_eq_lem_486 l i).2 j, sub_add_cancel]
    have e2 : ∑ i, z i * l (ω i w * ω j w - ω j w * ω i w) =
        l ((∑ i, z i • ω i w) * ω j w - ω j w * ∑ i, z i • ω i w) := by
      simp [Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [matrix_deriv_sum_le_lem]
    simp only [e1, smul_eq_mul, mul_add, Finset.sum_add_distrib, e2, hz, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, coeff_mem_lem_56 linear_recurrence_eq_lem_500.self_of_nhds hz]
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ fun k : s => ω k.1 a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h.self_of_nhds.1.fintypeLinearCombination_injective)
  let G : (d → ℂ) → Matrix s s ℂ := fun w => Matrix.of fun k m => g (ω m.1 w) k
  have CoreArithmeticNs3954 : G a = 1 := by
    ext k m
    simpa [G, Pi.single_apply, Matrix.one_apply] using congrFun (LinearMap.congr_fun hg (Pi.single m 1)) k
  have hG : ∀ k m, (fun w => G w k m) ∈ IsSqrtPrimeLePred ⊤ a := fun k m => h1 (LinearMap.proj k ∘ₗ g) m
  have MatrixLinearNs1222 : (G a).det ≠ 0 := by simp [CoreArithmeticNs3954]
  let x : s → (d → ℂ) → ℂ := fun k w => ∑ m : s, ν (ω m.1 w) * (G w)⁻¹ m k
  have hx : ∀ k, x k ∈ IsSqrtPrimeLePred ⊤ a := fun k => sum_mem_lem_462 _ fun m => norm_exists_lem_66 (h1 ν m) ((poly_tendsto_coeff_le_lem hG).2 MatrixLinearNs1222 m k)
  have dt := (poly_tendsto_coeff_le_lem hG).1.1.continuousAt.eventually_ne MatrixLinearNs1222
  have IsSubmoduleMatrixMatrixIffPred : ∀ᶠ w in 𝓝 a, ∀ m : s, ν (ω m.1 w) = ∑ k, x k w * G w k m := dt.mono fun w k m => by
    have := Matrix.vecMul_vecMul (fun m : s => ν (ω m.1 w)) (G w)⁻¹ (G w)
    rw [Matrix.nonsing_inv_mul _ (Ne.isUnit k), Matrix.vecMul_one] at this
    exact (congrFun this m).symm
  have IsAbelianHeightsLePred24 : ∀ k, ∀ᶠ w in 𝓝 a, x k w = x k a := fun k => hD _ (hx k) (by
    filter_upwards [polynomial_rings_eq_of_matrix_lem_166, h2, dt, IsSubmoduleMatrixMatrixIffPred.eventually_nhds, eventually_all.2 fun k => (hx k).1.eventually_analyticAt]
      with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372 z hz
    have core_arithmetic_le_of_matrix_zmod_lem : ∀ m : s, ∀ᶠ y in 𝓝 w, (ν - ∑ k, x k w • (LinearMap.proj k ∘ₗ g)) (ω m.1 y) =
        ∑ k, (x k y - x k w) * G y k m := fun m => linear_recurrence_eq_lem_844.mono fun y hy => by
      simp [hy m, sub_mul, G]
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero linear_recurrence_eq_lem_320 (v := fun k => fderiv ℂ (x k) w z) (funext fun m => ?_)) k
    have := deriv_sum_mem_of_diff_lem Finset.univ (fun k _ => (linear_recurrence_eq_lem_372 k).differentiableAt.sub_const (x k w))
      (fun k _ => (linear_recurrence_eq_lem_500 (LinearMap.proj k ∘ₗ g) m).1) (core_arithmetic_le_of_matrix_zmod_lem m) z
    rw [linear_recurrence_eq_lem_486 z hz _ (fun m => by simpa only [sub_self, zero_mul, Finset.sum_const_zero] using (core_arithmetic_le_of_matrix_zmod_lem m).self_of_nhds)] at this
    simp only [sub_self, zero_mul, zero_add, fderiv_sub_const] at this
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans this.symm)
  filter_upwards [h, IsSubmoduleMatrixMatrixIffPred, eventually_all.2 IsAbelianHeightsLePred24] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 i
  have : ∀ m : s, ν (ω m.1 w) = 0 := fun m => by simp [linear_recurrence_eq_lem_500 m, linear_recurrence_eq_lem_320, show ∀ k, x k a = 0 from fun k => by simp [x, hν]]
  rw [linear_recurrence_eq_lem_486.2 i]
  simp [this]

end OptimalSubvarieties.MatrixLinearNs1428.Q
