import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open _root_.Arithmetic2.MilnorWood.Order CoreArithmeticNs52 LinearRecurrenceNs140 Complex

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

theorem core_arithmetic_eq_lem_13218 : IsCoreArithmeticEqPred2474 := by
  intro core_arithmetic_eq_lem_7248 val_fld_1752 val_fld_984 val_fld_3206 val_fld_522 val_fld_3904 val_fld_3532 val_fld_5352 k d n Q A Ω v
    hR u e hu hcusp
  have mvpoly_poly_supp_mem_lem_114 := val_fld_984 k (d + 2) n
  have nat_deg_eq_of_mvpoly_poly_lem_12 : Continuous fun w : ℂ × LinearRecurrenceNs90 k (d + 2) n => w.2.tensorLiouvilleDef_6 w.1 :=
    continuousOn_univ.1 mvpoly_poly_supp_mem_lem_114.1.continuousOn
  have core_arithmetic_eq_lem_7230 : Continuous Q.all := (val_fld_3206 k d n Q).1
  obtain ⟨η, L, a, β, h_eq_hyp_4572⟩ := val_fld_522 k (d + 2) n (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → LinearRecurrenceNs90 k (d + 2) n, u' = fun s => (u s).tensorLiouvilleDef_6 (exp (η * I)) :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_660 : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × LinearRecurrenceNs90 k (d + 2) n => w.2.tensorLiouvilleDef_6 w.1)
      (f := fun s => (exp (η * I), u s)) nat_deg_eq_of_mvpoly_poly_lem_12.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have h_not_hyp_36 : ¬LinearRecurrenceNs90.IsLinearRecurrenceEqPred132 u' := fun h =>
    hcusp ((mvpoly_poly_supp_mem_lem_114.2 (u 0) (exp (η * I))).2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have h_step_hyp_56646 : IsLinearRecurrenceExistsPred16 (u' 0) L a β := by rw [hu']; exact h_eq_hyp_4572
  obtain ⟨O, hO, hcols⟩ := val_fld_3532 k d n Q (u' 0) L a β h_step_hyp_56646
  have hoff := val_fld_5352 k d n Q u' L a β v h_ne_zero_hyp_660 h_step_hyp_56646 h_not_hyp_36
  filter_upwards [core_arithmetic_eventually_lem_44 hu.eventually_analyticAt,
    core_arithmetic_eventually_lem_44 (h_ne_zero_hyp_660.eventually_mem hO), core_arithmetic_eventually_lem_44 hoff,
    self_mem_nhdsWithin] with r han core_arithmetic_prop_lem_2620 h_step_hyp_23286 (hr : 0 < r)
  intro x g hx0 hx h_eq_hyp_1346
  have h_step_hyp_58940 : ∀ θ, (u (circleMap 0 r θ)).CoreArithmeticNs3170 := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((mvpoly_poly_supp_mem_lem_114.2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.1.1 h
  have h_step_hyp_41202 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → ConvexMeasureNs1206 k (d + 2) n,
      (∀ z θ, (V z θ).1 = (u (circleMap 0 r θ)).tensorLiouvilleDef_6 (exp z)) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((mvpoly_poly_supp_mem_lem_114.2 _ _).2.2.1 (exp_ne_zero z)).2.1.2 (h_step_hyp_58940 θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × LinearRecurrenceNs90 k (d + 2) n => w.2.tensorLiouvilleDef_6 w.1)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) nat_deg_eq_of_mvpoly_poly_lem_12
        ((continuous_exp.comp continuous_fst).prodMk (h_step_hyp_41202.comp continuous_snd))).subtype_mk _⟩
  have h_step_hyp_53082 : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have matrix_linear_eq_lem_5150 : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact core_arithmetic_eq_lem_7708 z' n
  have h_step_hyp_47534 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → ConvexMeasureNs1206 k (d + 2) n := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let h_step_hyp_10336 : ℝ × ℝ → ConvexMeasureNs1206 k (d + 2) n := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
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
    have h := (core_arithmetic_eq_lem_7248.val_fld_586 _ A g).2 H h_ne_zero_hyp_124 h_step_hyp_3160
      (by rw [show (fun θ => H (θ, 0)) = x from funext h_ne_zero_hyp_280]; exact h_eq_hyp_1346)
    rwa [show (fun θ => H (θ, 1)) = fun θ => h_step_hyp_10336 (θ, θ) from funext h_le_hyp_1782] at h
  have h_log_height_le_hyp_4 : h_step_hyp_10336 (0, 0) ∈ Ω := by
    have h_mem_hyp_3012 : Continuous fun t : ℝ => H (0, t) :=
      h_ne_zero_hyp_124.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range h_mem_hyp_3012).subset_isClopen hR.1 ⟨x 0, ⟨0, h_ne_zero_hyp_280 0⟩, hx0⟩
    rw [← h_le_hyp_1782 0]
    exact hsub ⟨1, rfl⟩
  have artin_galois_prop_lem_1672 := core_arithmetic_eq_lem_7248.val_fld_3700 (ConvexMeasureNs18 (d + n + 2)) (MulAut (Order.CoreArithmeticNs212 (d + n + 2))) Q.R'.K
    Q.R'.cocycle
  let core_arithmetic_le_lem_1694 : ℝ → ConvexMeasureNs18 (d + n + 2) := fun θ => Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)
  have h_cont_hyp_112 : Continuous core_arithmetic_le_lem_1694 :=
    core_arithmetic_eq_lem_7230.comp (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have h_lt_hyp_1022 : Function.Periodic core_arithmetic_le_lem_1694 (2 * Real.pi) := fun θ =>
    congrArg Q.all (h_step_hyp_53082 _ _ _ _ (matrix_linear_eq_lem_5150 _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (artin_galois_prop_lem_1672.1 core_arithmetic_le_lem_1694 h_cont_hyp_112).1.exists
  have hy1 : ∀ θ : ℝ,
      (V (((θ + η : ℝ) : ℂ) * I) 0).1 = (V (((0 + η : ℝ) : ℂ) * I) 0).1.tensorLiouvilleDef_6 (exp (θ * I)) :=
    fun θ => by
      rw [hV, hV, ← (mvpoly_poly_supp_mem_lem_114.2 _ _).2.1, ← exp_add]
      congr 2
      push_cast
      ring
  have h_step_hyp_2324 := val_fld_1752 k (d + 2) n (d + n + 2) Q.pos (by omega)
  have h_step_hyp_12004 : IsCombinatoricsGraphEqPred20 (fun _ => 0) k g1 := by
    refine core_arithmetic_eq_lem_7248.val_fld_5048 (d + n + 2) Q.R' core_arithmetic_le_lem_1694 (fun _ => 0) (fun _ => 0) k g1 h_cont_hyp_112
      monotone_const (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : coeff_le_lem_2 (coreArithmeticDef_2378 (d + n + 2) (V (((0 + η : ℝ) : ℂ) * I) 0).1) =
        ∏ i, (X - C (Q.R'.y (core_arithmetic_le_lem_1694 0) i)) := by
      rw [← Q.all_eq]
      exact Q.R'.prod (core_arithmetic_le_lem_1694 0)
    show coeff_le_lem_2 (Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)).1 = _
    rw [Q.all_eq, hy1 θ, (h_step_hyp_2324.2 _).2.2 _ _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have h_eq_hyp_5280 := core_arithmetic_eq_lem_14224 h_step_hyp_12004
  have h_step_hyp_53306 : ComplexAnalyticNs154 Q.R'.K (fun θ => Q.all (h_step_hyp_10336 (θ, 0))) (g1 ^ e) := (artin_galois_prop_lem_1672.1 core_arithmetic_le_lem_1694 h_cont_hyp_112).2 g1 h_lt_hyp_1022 hg1 e
  have h_step_hyp_31468 : Continuous fun θ : ℝ => h_step_hyp_10336 (0, θ) :=
    h_card_eq_hyp_30.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (artin_galois_prop_lem_1672.1 (fun θ => Q.all (h_step_hyp_10336 (0, θ))) (core_arithmetic_eq_lem_7230.comp h_step_hyp_31468)).1.exists
  have h_step_hyp_16320 : ∀ θ, (h_step_hyp_10336 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol⟩ := (hcols (h_step_hyp_10336 (0, 0)) (by rw [h_step_hyp_16320]; exact core_arithmetic_prop_lem_2620 0)).1
  have hfix := val_fld_3904 (d + n + 2) Q.R' (fun θ => Q.all (h_step_hyp_10336 (0, θ))) L a col g' h_eq_hyp_4572.1.1
    (core_arithmetic_eq_lem_7230.comp h_step_hyp_31468) (fun θ => (hcols (h_step_hyp_10336 (0, θ)) (by rw [h_step_hyp_16320]; exact core_arithmetic_prop_lem_2620 θ)).1) hcol hg'
  have huniv : g' (coreArithmeticDef_36 Finset.univ) = coreArithmeticDef_36 Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have h_step_hyp_50694 := artin_galois_prop_lem_1672.2 (fun p => Q.all (h_step_hyp_10336 p)) (g1 ^ e) g' (core_arithmetic_eq_lem_7230.comp h_card_eq_hyp_30)
    (fun p => congrArg Q.all (h_step_hyp_53082 _ _ _ _
      (matrix_linear_eq_lem_5150 _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Q.all (h_step_hyp_53082 _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact h_step_hyp_47534 p.2))) h_step_hyp_53306 hg'
  obtain ⟨l, t, hw⟩ := h_step_hyp_23286 0 (h_step_hyp_10336 (0, 0)) col (h_step_hyp_16320 0) hcol
  refine (hR.2 (fun θ => h_step_hyp_10336 (θ, θ)) (g' * g1 ^ e) g
    (h_card_eq_hyp_30.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) h_log_height_le_hyp_4 h_step_hyp_50694.2 h_eq_hyp_7022).2 _ e hw ?_
  have hY : g' ((coreArithmeticDef_36 Finset.univ ^ k)⁻¹ ^ e) = (coreArithmeticDef_36 Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (coreArithmeticDef_36 Finset.univ ^ l * coreArithmeticDef_36 {p | col p ≤ t}) =
      coreArithmeticDef_36 Finset.univ ^ l * coreArithmeticDef_36 {p | col p ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have deriv_coeff_nat_deg_le_lem_6 : (coreArithmeticDef_36 (Finset.univ : Finset (Fin (d + n + 2))) ^ k)⁻¹ ^ e =
      (coreArithmeticDef_36 Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, h_eq_hyp_5280, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    deriv_coeff_nat_deg_le_lem_6, inv_inv]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
