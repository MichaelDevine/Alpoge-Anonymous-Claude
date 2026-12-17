import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open _root_.aux_sym_5167.aux_sym_7962.Order AuxNs102 AuxNs5779 Complex

private theorem eventually_nhds_of_complex_lem_4 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, P (circleMap 0 r θ) := by
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr θ
  apply hP
  rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
  exact hr.2

private theorem complex_exp_eq_lem_23 {r : ℝ} (hr : 0 < r) (θ : ℝ) (e : ℤ) :
    circleMap 0 r θ ^ e = exp (((e * Real.log r : ℝ) : ℂ) + ((e * θ : ℝ) : ℂ) * I) := by
  have h : circleMap 0 r θ = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
    rw [circleMap, zero_add, exp_add, ← ofReal_exp, Real.exp_log hr]
  rw [h, ← exp_int_mul]
  push_cast
  ring_nf

private theorem exp_eq_of_complex_lem_5 (z : ℂ) (n : ℤ) :
    exp (z + n * (2 * Real.pi * I)) = exp z := by
  rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem finset_eq_lem_93 {d m : ℕ} {φ : MulAut (Order.aux_sym_348 d)}
    (h : auxDef_9720 (fun _ => 0) m φ) : φ = MulAut.conj ((aux_sym_160 Finset.univ ^ m)⁻¹) := by
  have hb : ∀ i, aux_sym_55 (fun _ : Fin d => 0) i = Finset.univ := fun i => by ext; simp [aux_sym_55]
  have hφ : φ.toMonoidHom = (MulAut.conj ((aux_sym_160 Finset.univ ^ m)⁻¹)).toMonoidHom := by
    apply PresentedGroup.ext
    intro i
    have hi := h i
    simp only [hb, gen] at hi
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    exact hi
  exact MulEquiv.ext fun w => DFunLike.congr_fun hφ w

theorem aux_lem_17101 : auxDef_11636 := by
  intro aux_sym_3265 aux_sym_3071 aux_sym_1892 aux_sym_5397 aux_sym_1196 aux_sym_6524 aux_sym_5943 aux_sym_8745 k d n Q A Ω v
    hR u e hu hcusp
  have aux_sym_9897 := aux_sym_1892 k (d + 2) n
  have aux_sym_3318 : Continuous fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1 :=
    continuousOn_univ.1 aux_sym_9897.1.continuousOn
  have aux_sym_3246 : Continuous Q.all := (aux_sym_5397 k d n Q).1
  obtain ⟨η, L, a, β, h_step_26491⟩ := aux_sym_1196 k (d + 2) n (u 0) Q.pos
  obtain ⟨u', hu'⟩ : ∃ u' : ℂ → AuxNs3673 k (d + 2) n, u' = fun s => (u s).aux_sym_226 (exp (η * I)) :=
    ⟨_, rfl⟩
  have h_step_19278 : ContinuousAt u' 0 := by
    rw [hu']
    exact ContinuousAt.comp (g := fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1)
      (f := fun s => (exp (η * I), u s)) aux_sym_3318.continuousAt (continuousAt_const.prodMk hu.continuousAt)
  have h_step_10096 : ¬AuxNs3673.complexDef_341 u' := fun h =>
    hcusp ((aux_sym_9897.2 (u 0) (exp (η * I))).2.2.2 (norm_exp_ofReal_mul_I η) u (hu' ▸ h))
  have h_step_50155 : auxDef_2632 (u' 0) L a β := by rw [hu']; exact h_step_26491
  obtain ⟨O, hO, hcols⟩ := aux_sym_5943 k d n Q (u' 0) L a β h_step_50155
  have hoff := aux_sym_8745 k d n Q u' L a β v h_step_19278 h_step_50155 h_step_10096
  filter_upwards [eventually_nhds_of_complex_lem_4 hu.eventually_analyticAt,
    eventually_nhds_of_complex_lem_4 (h_step_19278.eventually_mem hO), eventually_nhds_of_complex_lem_4 hoff,
    self_mem_nhdsWithin] with r han aux_sym_7472 h_step_20602 (hr : 0 < r)
  intro x g hx0 hx h_step_7790
  have h_step_52168 : ∀ θ, (u (circleMap 0 r θ)).aux_sym_8606 := fun θ => by
    have h := (x θ).2
    rw [hx θ] at h
    exact ((aux_sym_9897.2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center hr.ne'))).2.1.1 h
  have h_step_36366 : Continuous fun θ => u (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := u) (f := circleMap 0 r) (han θ).continuousAt
        (continuous_circleMap 0 r).continuousAt
  obtain ⟨V, hV, hVc⟩ : ∃ V : ℂ → ℝ → AuxNs3805 k (d + 2) n,
      (∀ z θ, (V z θ).1 = (u (circleMap 0 r θ)).aux_sym_226 (exp z)) ∧
        Continuous fun p : ℂ × ℝ => V p.1 p.2 :=
    ⟨fun z θ => ⟨_, ((aux_sym_9897.2 _ _).2.2.1 (exp_ne_zero z)).2.1.2 (h_step_52168 θ)⟩, fun _ _ => rfl,
      (Continuous.comp (g := fun w : ℂ × AuxNs3673 k (d + 2) n => w.2.aux_sym_226 w.1)
        (f := fun p : ℂ × ℝ => (exp p.1, u (circleMap 0 r p.2))) aux_sym_3318
        ((continuous_exp.comp continuous_fst).prodMk (h_step_36366.comp continuous_snd))).subtype_mk _⟩
  have h_step_46993 : ∀ z z' θ θ', exp z = exp z' → circleMap 0 r θ = circleMap 0 r θ' →
      V z θ = V z' θ' :=
    fun z z' θ θ' h h' => Subtype.ext (by rw [hV, hV, h, h'])
  have aux_sym_4200 : ∀ (z z' : ℂ) (n : ℤ), z = z' + n * (2 * Real.pi * I) → exp z = exp z' := by
    rintro z z' n rfl
    exact exp_eq_of_complex_lem_5 z' n
  have h_step_42026 : ∀ θ, circleMap 0 r (θ + 2 * Real.pi) = circleMap 0 r θ := periodic_circleMap 0 r
  let H : ℝ × ℝ → AuxNs3805 k (d + 2) n := fun p =>
    V ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I) p.1
  let h_step_9089 : ℝ × ℝ → AuxNs3805 k (d + 2) n := fun p => V ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I) p.2
  have h_step_3871 : Continuous H := hVc.comp (f := fun p : ℝ × ℝ =>
    ((((1 - p.2) * ((e : ℝ) * Real.log r) : ℝ) : ℂ) + (((e : ℝ) * p.1 + p.2 * η : ℝ) : ℂ) * I, p.1))
    (by fun_prop)
  have h_step_18364 : Continuous h_step_9089 :=
    hVc.comp (f := fun p : ℝ × ℝ => ((((e : ℝ) * p.1 + η : ℝ) : ℂ) * I, p.2)) (by fun_prop)
  have h_step_8519 : ∀ θ, H (θ, 0) = x θ := fun θ => Subtype.ext (by
    show (V _ θ).1 = (x θ).1
    rw [hV, hx θ, complex_exp_eq_lem_23 hr θ e]
    congr 2
    push_cast
    ring)
  have h_step_2734 : ∀ t, H (2 * Real.pi, t) = H (0, t) := fun t =>
    h_step_46993 _ _ _ _ (aux_sym_4200 _ _ e (by push_cast; ring)) (by rw [← zero_add (2 * Real.pi)]; exact h_step_42026 0)
  have h_step_6656 : ∀ θ, H (θ, 1) = h_step_9089 (θ, θ) := fun θ =>
    h_step_46993 _ _ _ _ (by congr 1; push_cast; ring) rfl
  have h_step_40276 : continuousDef A (fun θ => h_step_9089 (θ, θ)) g := by
    have h := (aux_sym_3265.aux_sym_1261 _ A g).2 H h_step_3871 h_step_2734
      (by rw [show (fun θ => H (θ, 0)) = x from funext h_step_8519]; exact h_step_7790)
    rwa [show (fun θ => H (θ, 1)) = fun θ => h_step_9089 (θ, θ) from funext h_step_6656] at h
  have h_step_13186 : h_step_9089 (0, 0) ∈ Ω := by
    have h_step_38872 : Continuous fun t : ℝ => H (0, t) :=
      h_step_3871.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    have hsub := (isPreconnected_range h_step_38872).subset_isClopen hR.1 ⟨x 0, ⟨0, h_step_8519 0⟩, hx0⟩
    rw [← h_step_6656 0]
    exact hsub ⟨1, rfl⟩
  have aux_sym_5811 := aux_sym_3265.aux_sym_6177 (AuxNs46 (d + n + 2)) (MulAut (Order.aux_sym_348 (d + n + 2))) Q.R'.K
    Q.R'.cocycle
  let aux_sym_2778 : ℝ → AuxNs46 (d + n + 2) := fun θ => Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)
  have h_step_24324 : Continuous aux_sym_2778 :=
    aux_sym_3246.comp (hVc.comp (f := fun θ : ℝ => (((θ + η : ℝ) : ℂ) * I, (0 : ℝ))) (by fun_prop))
  have h_step_25633 : Function.Periodic aux_sym_2778 (2 * Real.pi) := fun θ =>
    congrArg Q.all (h_step_46993 _ _ _ _ (aux_sym_4200 _ _ 1 (by push_cast; ring)) rfl)
  obtain ⟨g1, hg1⟩ := (aux_sym_5811.1 aux_sym_2778 h_step_24324).1.exists
  have hy1 : ∀ θ : ℝ,
      (V (((θ + η : ℝ) : ℂ) * I) 0).1 = (V (((0 + η : ℝ) : ℂ) * I) 0).1.aux_sym_226 (exp (θ * I)) :=
    fun θ => by
      rw [hV, hV, ← (aux_sym_9897.2 _ _).2.1, ← exp_add]
      congr 2
      push_cast
      ring
  have h_step_1991 := aux_sym_3071 k (d + 2) n (d + n + 2) Q.pos (by omega)
  have h_step_10574 : auxDef_9720 (fun _ => 0) k g1 := by
    refine aux_sym_3265.aux_sym_8283 (d + n + 2) Q.R' aux_sym_2778 (fun _ => 0) (fun _ => 0) k g1 h_step_24324
      monotone_const (fun _ _ _ => rfl) (fun _ _ h => absurd h (lt_irrefl 0)) (fun θ => ?_) hg1
    have h0 : aux_decl_332 (aux_sym_9001 (d + n + 2) (V (((0 + η : ℝ) : ℂ) * I) 0).1) =
        ∏ i, (X - C (Q.R'.y (aux_sym_2778 0) i)) := by
      rw [← Q.all_eq]
      exact Q.R'.prod (aux_sym_2778 0)
    show aux_decl_332 (Q.all (V (((θ + η : ℝ) : ℂ) * I) 0)).1 = _
    rw [Q.all_eq, hy1 θ, (h_step_1991.2 _).2.2 _ _ h0]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← exp_nat_mul]
    simp only [zero_add, sub_zero, mul_assoc]
  have h_step_30495 := finset_eq_lem_93 h_step_10574
  have h_step_47203 : aux_sym_8435 Q.R'.K (fun θ => Q.all (h_step_9089 (θ, 0))) (g1 ^ e) := (aux_sym_5811.1 aux_sym_2778 h_step_24324).2 g1 h_step_25633 hg1 e
  have h_step_27758 : Continuous fun θ : ℝ => h_step_9089 (0, θ) :=
    h_step_18364.comp (f := fun θ : ℝ => ((0 : ℝ), θ)) (by fun_prop)
  obtain ⟨g', hg'⟩ := (aux_sym_5811.1 (fun θ => Q.all (h_step_9089 (0, θ))) (aux_sym_3246.comp h_step_27758)).1.exists
  have h_step_14372 : ∀ θ, (h_step_9089 (0, θ)).1 = u' (circleMap 0 r θ) := fun θ => by
    show (V _ θ).1 = _
    rw [hV, hu']
    dsimp only
    congr 2
    push_cast
    ring
  obtain ⟨col, hcol⟩ := (hcols (h_step_9089 (0, 0)) (by rw [h_step_14372]; exact aux_sym_7472 0)).1
  have hfix := aux_sym_6524 (d + n + 2) Q.R' (fun θ => Q.all (h_step_9089 (0, θ))) L a col g' h_step_26491.1.1
    (aux_sym_3246.comp h_step_27758) (fun θ => (hcols (h_step_9089 (0, θ)) (by rw [h_step_14372]; exact aux_sym_7472 θ)).1) hcol hg'
  have huniv : g' (aux_sym_160 Finset.univ) = aux_sym_160 Finset.univ := by
    have h := (hfix L).1
    rwa [show (Finset.univ.filter fun i => col i ≤ L) = Finset.univ from
      Finset.filter_true_of_mem fun i _ => (hcol.2 i).1.le] at h
  have h_step_44887 := aux_sym_5811.2 (fun p => Q.all (h_step_9089 p)) (g1 ^ e) g' (aux_sym_3246.comp h_step_18364)
    (fun p => congrArg Q.all (h_step_46993 _ _ _ _
      (aux_sym_4200 _ _ e (by simp only [Prod.fst_add]; push_cast; ring)) (by simp)))
    (fun p => congrArg Q.all (h_step_46993 _ _ _ _ (by simp)
      (by simp only [Prod.snd_add]; exact h_step_42026 p.2))) h_step_47203 hg'
  obtain ⟨l, t, hw⟩ := h_step_20602 0 (h_step_9089 (0, 0)) col (h_step_14372 0) hcol
  refine (hR.2 (fun θ => h_step_9089 (θ, θ)) (g' * g1 ^ e) g
    (h_step_18364.comp (f := fun θ : ℝ => (θ, θ)) (by fun_prop)) h_step_13186 h_step_44887.2 h_step_40276).2 _ e hw ?_
  have hY : g' ((aux_sym_160 Finset.univ ^ k)⁻¹ ^ e) = (aux_sym_160 Finset.univ ^ k)⁻¹ ^ e := by
    rw [map_zpow, map_inv, map_pow, huniv]
  have hW : g' (aux_sym_160 Finset.univ ^ l * aux_sym_160 {p | col p ≤ t}) =
      aux_sym_160 Finset.univ ^ l * aux_sym_160 {p | col p ≤ t} := by
    rw [map_mul, map_pow, huniv, (hfix t).1]
  have aux_sym_5406 : (aux_sym_160 (Finset.univ : Finset (Fin (d + n + 2))) ^ k)⁻¹ ^ e =
      (aux_sym_160 Finset.univ ^ ((k : ℤ) * e))⁻¹ := by
    rw [inv_zpow, zpow_mul, zpow_natCast]
  rw [MulAut.mul_apply, h_step_30495, ← map_zpow, MulAut.conj_apply, map_mul, map_mul, map_inv, hY, hW,
    aux_sym_5406, inv_inv]

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
