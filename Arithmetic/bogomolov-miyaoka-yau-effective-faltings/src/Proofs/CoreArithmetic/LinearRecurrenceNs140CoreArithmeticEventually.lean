import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open _root_.Arithmetic2.MilnorWood.Order CoreArithmeticNs52 Complex

private theorem core_arithmetic_eventually_lem_44 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem log_eq_lem_132 {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem core_arithmetic_eq_lem_7708 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem core_arithmetic_eq_lem_14224 {d m : ℕ} {φ : MulAut (Order.CoreArithmeticNs212 d)}
    (h : IsCombinatoricsGraphEqPred20 (fun _ => 0) m φ) : φ = MulAut.conj ((coreArithmeticDef_36 Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, core_arithmetic_prop_of_matrix_lem (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [core_arithmetic_prop_of_matrix_lem]
  have hφ : φ.toMonoidHom = (MulAut.conj ((coreArithmeticDef_36 Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

private theorem cont_eq_lem_242 {X : Type*} [TopologicalSpace X] {k d : ℕ} {f : X → CoreArithmeticNs3170 k d}
    (hf : Continuous f) : Continuous fun x => (f x).poly_deriv_ne_zero_lem := by
  unfold CoreArithmeticNs3170.poly_deriv_ne_zero_lem
  exact ((continuous_snd.comp continuous_subtype_val).comp hf).subtype_mk _

theorem core_arithmetic_eq_lem_15240 : IsCoreArithmeticEqPred1690 := by
  intro val_fld_3700 _ _ val_fld_5048 val_fld_3660 val_fld_586 zmodDef_138 val_fld_5382 val_fld_4922 val_fld_2102 k d Q A Ω v
    hR u e hu hcusp
  have mvpoly_poly_supp_mem_lem_114 := val_fld_3660 k (d + 2)
  have nat_deg_eq_of_mvpoly_poly_lem_12 : Continuous fun w : ℂ × Plane k (d + 2) => Plane.tensorLiouvilleDef_6 w.1 w.2 :=
    continuousOn_univ.1 mvpoly_poly_supp_mem_lem_114.1.continuousOn
  obtain ⟨η, L, a, β, h_eq_hyp_4572⟩ := zmodDef_138 k (d + 2) (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → Plane k (d + 2), u' = fun s => Plane.tensorLiouvilleDef_6 (exp (η * I)) (u s) :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_660 : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × Plane k (d + 2) => Plane.tensorLiouvilleDef_6 w.1 w.2)
      (f := fun s => (exp (η * I), u s)) nat_deg_eq_of_mvpoly_poly_lem_12.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have h_not_hyp_36 : ¬Plane.IsLinearRecurrenceEqPred132 u' := fun h =>
    hcusp ((mvpoly_poly_supp_mem_lem_114.2 (u 0) (exp (η * I))).2.2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have h_step_hyp_56646 : ConvexMeasureNs98 (u' 0) L a β := by rw [hu']; exact h_eq_hyp_4572
  obtain ⟨-, O, hO, hcols⟩ := val_fld_5382 k d Q (u' 0) L a β h_step_hyp_56646
  have hoff := val_fld_2102 k d Q u' L a β v h_ne_zero_hyp_660 h_step_hyp_56646 h_not_hyp_36
  filter_upwards [core_arithmetic_eventually_lem_44 hu.eventually_analyticAt,
    core_arithmetic_eventually_lem_44 (h_ne_zero_hyp_660.eventually_mem hO), core_arithmetic_eventually_lem_44 hoff,
    self_mem_nhdsWithin] with r han core_arithmetic_prop_lem_2620 h_step_hyp_23286 (hr : 0 < r)
  intro x g hx0 hx h_eq_hyp_1346
  have h_step_hyp_58940 : ∀ θ, (u (circleMap 0 r θ)).CoreArithmeticNs3170 := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((mvpoly_poly_supp_mem_lem_114.2 _ _).2.2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.2.1 h
  have h_step_hyp_41202 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → CoreArithmeticNs3170 k (d + 2),
      (∀ z θ, (V z θ).1 = Plane.tensorLiouvilleDef_6 (exp z) (u (circleMap 0 r θ))) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((mvpoly_poly_supp_mem_lem_114.2 _ _).2.2.2.1 (exp_ne_zero z)).2.2.2 (h_step_hyp_58940 θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × Plane k (d + 2) => Plane.tensorLiouvilleDef_6 w.1 w.2)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) nat_deg_eq_of_mvpoly_poly_lem_12
        ((continuous_exp.comp continuous_fst).prodMk (h_step_hyp_41202.comp continuous_snd))).subtype_mk _⟩
  have h_step_hyp_53082 : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have matrix_linear_eq_lem_5150 : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact core_arithmetic_eq_lem_7708 z' n
  have h_step_hyp_47534 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → CoreArithmeticNs3170 k (d + 2) := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let h_step_hyp_10336 : ℝ × ℝ → CoreArithmeticNs3170 k (d + 2) := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have h_ne_zero_hyp_124 : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have h_card_eq_hyp_30 : Continuous h_step_hyp_10336 :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have h_ne_zero_hyp_280 : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, log_eq_lem_132 hr θ e]
    congr 2
    push_cast
    ring)
  have h_step_hyp_3160 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    h_step_hyp_53082 _ _ _ _ (matrix_linear_eq_lem_5150 _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact h_step_hyp_47534 0)
  have h_le_hyp_1782 : ∀ θ, H (θ, 1) = h_step_hyp_10336 (θ, θ) := fun θ =>
    h_step_hyp_53082 _ _ _ _ (by congr 1; push_cast; ring) rfl
  have h_eq_hyp_7022 : IsContExistsPred A (fun θ => h_step_hyp_10336 (θ, θ)) g := by
    have h := (val_fld_586 _ A g).2 H h_ne_zero_hyp_124 h_step_hyp_3160
      (by rw [show (fun θ => H (θ, 0)) = x from funext h_ne_zero_hyp_280]; exact h_eq_hyp_1346)
    rwa [show (fun θ => H (θ, 1)) = fun θ => h_step_hyp_10336 (θ, θ) from funext h_le_hyp_1782] at h
  have h_log_height_le_hyp_4 : h_step_hyp_10336 (0, 0) ∈ Ω := by
    have h_mem_hyp_3012 : Continuous fun t : ℝ => H (0, t) :=
      h_ne_zero_hyp_124.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range h_mem_hyp_3012).subset_isClopen hR.1 ⟨x 0, ⟨0, h_ne_zero_hyp_280 0⟩, hx0⟩
    rw [← h_le_hyp_1782 0]
    exact hsub ⟨1, rfl⟩
  have artin_galois_prop_lem_1672 := val_fld_3700 (ConvexMeasureNs18 (d + 2)) (MulAut (Order.CoreArithmeticNs212 (d + 2))) Q.R.K Q.R.cocycle
  let core_arithmetic_le_lem_1694 : ℝ → ConvexMeasureNs18 (d + 2) := fun θ => (V (((θ + η : ℝ) : ℂ) * I) 0).poly_deriv_ne_zero_lem
  have h_cont_hyp_112 : Continuous core_arithmetic_le_lem_1694 := cont_eq_lem_242
    (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have h_lt_hyp_1022 : Function.Periodic core_arithmetic_le_lem_1694 (2 * Real.pi) := fun θ =>
    congrArg CoreArithmeticNs3170.poly_deriv_ne_zero_lem (h_step_hyp_53082 _ _ _ _ (matrix_linear_eq_lem_5150 _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (artin_galois_prop_lem_1672.1 core_arithmetic_le_lem_1694 h_cont_hyp_112).1.exists
  have hy1 : ∀ θ : ℝ,
      (core_arithmetic_le_lem_1694 θ).1 = (Plane.tensorLiouvilleDef_6 (exp (θ * I)) (V (((0 + η : ℝ) : ℂ) * I) 0).1).2 := fun θ => by
    show (V _ 0).1.2 = _
    rw [hV, hV, ← (mvpoly_poly_supp_mem_lem_114.2 _ _).2.1, ← exp_add]
    congr 3
    push_cast
    ring
  have h_step_hyp_12004 : IsCombinatoricsGraphEqPred20 (fun _ => 0) k g1 := by
    refine val_fld_5048 (d + 2) Q.R core_arithmetic_le_lem_1694 (fun _ => 0) (fun _ => 0) k g1 h_cont_hyp_112 monotone_const
      (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : coeff_le_lem_2 (V (((0 + η : ℝ) : ℂ) * I) 0).1.2 = ∏ i, (X - C (Q.R.y (core_arithmetic_le_lem_1694 0) i)) :=
      Q.R.prod (core_arithmetic_le_lem_1694 0)
    rw [hy1 θ, (mvpoly_poly_supp_mem_lem_114.2 _ (exp (θ * I))).2.2.1 _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have h_eq_hyp_5280 := core_arithmetic_eq_lem_14224 h_step_hyp_12004
  have h_step_hyp_53306 : ComplexAnalyticNs154 Q.R.K (fun θ => (h_step_hyp_10336 (θ, 0)).poly_deriv_ne_zero_lem) (g1 ^ e) := (artin_galois_prop_lem_1672.1 core_arithmetic_le_lem_1694 h_cont_hyp_112).2 g1 h_lt_hyp_1022 hg1 e
  have h_step_hyp_31468 : Continuous fun θ : ℝ => h_step_hyp_10336 (0, θ) :=
    h_card_eq_hyp_30.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (artin_galois_prop_lem_1672.1 (fun θ => (h_step_hyp_10336 (0, θ)).poly_deriv_ne_zero_lem) (cont_eq_lem_242 h_step_hyp_31468)).1.exists
  have h_step_hyp_16320 : ∀ θ, (h_step_hyp_10336 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol, -⟩ := hcols (h_step_hyp_10336 (0, 0)) (by rw [h_step_hyp_16320]; exact core_arithmetic_prop_lem_2620 0)
  have hfix := val_fld_4922 k (d + 2) Q.R (fun θ => h_step_hyp_10336 (0, θ)) L a col g' h_eq_hyp_4572.1 h_step_hyp_31468
    (fun θ => (hcols (h_step_hyp_10336 (0, θ)) (by rw [h_step_hyp_16320]; exact core_arithmetic_prop_lem_2620 θ)).imp fun _ h => h.1) hcol hg'
  have huniv : g' (coreArithmeticDef_36 Finset.univ) = coreArithmeticDef_36 Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have h_step_hyp_50694 := artin_galois_prop_lem_1672.2 (fun p => (h_step_hyp_10336 p).poly_deriv_ne_zero_lem) (g1 ^ e) g' (cont_eq_lem_242 h_card_eq_hyp_30)
    (fun p => congrArg CoreArithmeticNs3170.poly_deriv_ne_zero_lem (h_step_hyp_53082 _ _ _ _
      (matrix_linear_eq_lem_5150 _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg CoreArithmeticNs3170.poly_deriv_ne_zero_lem (h_step_hyp_53082 _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact h_step_hyp_47534 p.2))) h_step_hyp_53306 hg'
  obtain ⟨n, t, hw⟩ := h_step_hyp_23286 0 (h_step_hyp_10336 (0, 0)) col (h_step_hyp_16320 0) hcol
  refine (hR.2 (fun θ => h_step_hyp_10336 (θ, θ)) (g' * g1 ^ e) g
    (h_card_eq_hyp_30.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) h_log_height_le_hyp_4 h_step_hyp_50694.2 h_eq_hyp_7022).2 _ e hw ?_
  have hY : g' ((coreArithmeticDef_36 Finset.univ ^ k)⁻¹ ^ e) = (coreArithmeticDef_36 Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {j | col j ≤ t}) =
      coreArithmeticDef_36 Finset.univ ^ n * coreArithmeticDef_36 {j | col j ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have deriv_coeff_nat_deg_le_lem_6 : (coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + 2))) ^ k)⁻¹ ^ e =
      (coreArithmeticDef_36 Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, h_eq_hyp_5280, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    deriv_coeff_nat_deg_le_lem_6, inv_inv]

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
