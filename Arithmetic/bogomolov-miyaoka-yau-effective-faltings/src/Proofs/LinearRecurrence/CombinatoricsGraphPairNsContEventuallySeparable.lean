import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

variable {k d : ℕ}

private lemma cont_eventually_of_separable_lem (hP : CoreArithmeticStruct388) (hk : 0 < k) (u : Plane k d) (T y : ℂ)
    (hs : (u.F T).Separable) (hr : (u.F T).IsRoot y) :
    ∃ (σ : Plane k d × ℂ → ℂ) (N : Set (Plane k d × ℂ)) (ε : ℝ), 0 < ε ∧ IsOpen N ∧ (u, T) ∈ N ∧
      ContinuousOn σ N ∧ σ (u, T) = y ∧ ∀ p ∈ N, (p.1.F p.2).Separable ∧ (p.1.F p.2).IsRoot (σ p) ∧
        ‖σ p - y‖ < ε / 2 ∧ ∀ y', (p.1.F p.2).IsRoot y' → ‖y' - y‖ < ε → y' = σ p := by
  obtain ⟨hcov, h_step_hyp_26688, -⟩ := hP k d hk
  let E := {z : (Plane k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let e₀ : E := ⟨((u, T), y), hr⟩
  obtain ⟨e, he₀, hfe⟩ := hcov.isLocalHomeomorphOn e₀ hs
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 e.open_source
  have ht₀ : ((u, T), y) ∈ t := by
    have : e₀ ∈ Subtype.val ⁻¹' t := hte ▸ he₀
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ ht₀
  have h_step_hyp_27034 : ∀ q ∈ e.source, (e q) = q.1.1 := fun q _ => by rw [← hfe]
  have hsymm : ∀ p ∈ e.target, (e.symm p).1.1 = p := fun p hp => by
    rw [← h_step_hyp_27034 _ (e.map_target hp), e.right_inv hp]
  set σ : Plane k d × ℂ → ℂ := fun p => (e.symm p).1.2 with h_step_hyp_62168
  have h_cont_hyp_160 : ContinuousOn σ e.target :=
    (by fun_prop : Continuous fun q : E => q.1.2).comp_continuousOn e.continuousOn_symm
  have hT : (u, T) ∈ e.target := by
    have := e.map_source he₀
    rwa [h_step_hyp_27034 _ he₀] at this
  have h_step_hyp_59844 : σ (u, T) = y := by
    have : e.symm (e e₀) = e₀ := e.left_inv he₀
    rw [h_step_hyp_27034 _ he₀] at this
    show (e.symm (u, T)).1.2 = y
    rw [this]
  set N₀ := e.target ∩ ball (u, T) ε ∩ {w | (w.1.F w.2).Separable}
  have hN₀ : IsOpen N₀ := (e.open_target.inter isOpen_ball).inter h_step_hyp_26688
  refine ⟨σ, N₀ ∩ σ ⁻¹' ball y (ε / 2), ε, hε, (h_cont_hyp_160.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hN₀ isOpen_ball,
    ⟨⟨⟨hT, mem_ball_self hε⟩, hs⟩, by simp [h_step_hyp_59844, hε]⟩,
    h_cont_hyp_160.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)), h_step_hyp_59844,
    fun p hp => ?_⟩
  obtain ⟨⟨⟨matrix_linear_exists_lem_288, hpb⟩, hps⟩, h_step_hyp_35794⟩ := hp
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (p.1.F p.2).IsRoot (σ p) := by
    have := (e.symm p).2
    rwa [hsymm p matrix_linear_exists_lem_288] at this
  refine ⟨?_, witt_subspace_prop_of_mvpoly_poly_lem_138, by simpa [dist_eq_norm] using h_step_hyp_35794, fun y' hy' hdy => ?_⟩
  · exact hps
  · let q : E := ⟨(p, y'), hy'⟩
    have hq : q ∈ e.source := by
      have : q.1 ∈ t := hball (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hpb, by simpa [dist_eq_norm] using hdy⟩)
      rw [← hte]; exact this
    have h1 : e.symm (e q) = q := e.left_inv hq
    rw [h_step_hyp_27034 _ hq] at h1
    change e.symm p = q at h1
    show y' = (e.symm p).1.2
    rw [h1]

private lemma linear_recurrence_eventually_lem (hP : CoreArithmeticStruct388) (hk : 0 < k) (u : Plane k d) (x : ℝ) :
    ∀ᶠ b in 𝓝[≠] x, ∀ t, MatrixLinearNs2330 u b t := by
  have hfin : {T | ¬(u.F T).Separable}.Finite := ((hP k d hk).2.2 u).2.1
  have hB : (Complex.re '' {T | ¬(u.F T).Separable} \ {x})ᶜ ∈ 𝓝 x :=
    ((hfin.image _).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with b hb hbx t
  by_contra h_step_hyp_23802
  exact hb ⟨⟨⟨b, t⟩, h_step_hyp_23802, rfl⟩, hbx⟩

private lemma linear_recurrence_prop_lem_94 (S : Frame k d) {u : Plane k d} {a : ℝ} (h : ℝ) (ha : ∀ t, MatrixLinearNs2330 u a t) (j : Fin k) :
    (u.F ⟨a, h⟩).IsRoot (S.Y j (u, a, h)) := by
  have hm := (S.line u a h ha).1.mapsTo (mem_univ j)
  rw [mem_rootSet] at hm
  simpa [IsRoot, coe_aeval_eq_eval] using hm.2

private lemma linear_recurrence_exists_lem_26 (S : Frame k d) {u : Plane k d} {a h : ℝ} {y : ℂ} (ha : ∀ t, MatrixLinearNs2330 u a t)
    (hy : (u.F ⟨a, h⟩).IsRoot y) : ∃ j, S.Y j (u, a, h) = y := by
  have hm : y ∈ (u.F ⟨a, h⟩).rootSet ℂ :=
    mem_rootSet.2 ⟨(ha h).ne_zero, by simpa [coe_aeval_eq_eval] using hy⟩
  obtain ⟨j, -, hj⟩ := (S.line u a h ha).1.surjOn hm
  exact ⟨j, hj⟩

private lemma linear_recurrence_eq_of_cont_lem_6 : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem linear_recurrence_eq_lem_512 : IsCoreArithmeticEqPred2828 := by
  intro C k d S u hk z hz
  obtain ⟨-, hsep, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hz
  obtain ⟨σ, N, ε, hε, h_step_hyp_12358, hN, h_cont_hyp_160, h_step_hyp_25610, h_lt_hyp_628⟩ := cont_eventually_of_separable_lem C.val_fld_6602 hk u z.1 z.2 hsep witt_subspace_prop_of_mvpoly_poly_lem_138
  set x₀ := z.1.re with hx₀
  set h := z.1.im with hh
  set L : ℝ → Plane k d × ℂ := fun x => (u, ⟨x, h⟩) with h_log_abs_hyp_20
  have hLc : Continuous L := continuous_const.prodMk (linear_recurrence_eq_of_cont_lem_6.comp (continuous_id.prodMk continuous_const))
  have h_lt_hyp_1648 : L x₀ = (u, z.1) := by simp [h_log_abs_hyp_20, hx₀, hh]
  obtain ⟨ρ, hρ, h_le_hyp_12874⟩ := Metric.eventually_nhds_iff.1 (hLc.tendsto x₀ (h_lt_hyp_1648 ▸ h_step_hyp_12358.mem_nhds hN))
  have hright : ∀ᶠ b in 𝓝[>] x₀, ∀ t, MatrixLinearNs2330 u b t :=
    (linear_recurrence_eventually_lem C.val_fld_6602 hk u x₀).filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  obtain ⟨c, hc, h_mem_hyp_3966⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set c' := min c (x₀ + ρ / 2) with hc'
  have h_lt_hyp_138 : x₀ < c' := lt_min hc (by linarith)
  have hI : ∀ b ∈ Ioo x₀ c', (∀ t, MatrixLinearNs2330 u b t) ∧ L b ∈ N := fun b hb =>
    ⟨h_mem_hyp_3966 ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩, h_le_hyp_12874 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2, min_le_right c (x₀ + ρ / 2)])⟩
  have h_exists_hyp_396 : ∀ b ∈ Ioo x₀ c', ∃ j, S.Y j (u, b, h) = σ (L b) := fun b hb =>
    linear_recurrence_exists_lem_26 S (hI b hb).1 (h_lt_hyp_628 _ (hI b hb).2).2.1
  classical
  let J : ℝ → Fin k := fun b => if hb : ∃ j, S.Y j (u, b, h) = σ (L b) then hb.choose else ⟨0, hk⟩
  have matrix_eq_zero_lem_168 : ∀ b ∈ Ioo x₀ c', S.Y (J b) (u, b, h) = σ (L b) := fun b hb => by
    simp only [J, dite_eq_left (h_exists_hyp_396 b hb)]; exact (h_exists_hyp_396 b hb).choose_spec
  have h_step_hyp_13894 : ∀ b₀ ∈ Ioo x₀ c', ∀ᶠ b in 𝓝 b₀, J b = J b₀ := fun b₀ hb₀ => by
    have hY : ContinuousAt (fun b : ℝ => S.Y (J b₀) (u, b, h)) b₀ :=
      ((S.line u b₀ h (hI b₀ hb₀).1).2.1 (J b₀)).comp (f := fun b : ℝ => (u, b, h)) (by fun_prop)
    have zmodDef_48 : S.Y (J b₀) (u, b₀, h) ∈ ball z.2 ε := by
      rw [mem_ball, dist_eq_norm, matrix_eq_zero_lem_168 b₀ hb₀]; linarith [(h_lt_hyp_628 _ (hI b₀ hb₀).2).2.2.1]
    filter_upwards [hY.eventually (isOpen_ball.mem_nhds zmodDef_48), isOpen_Ioo.mem_nhds hb₀] with b hb h_eq_hyp_5670
    have h1 : S.Y (J b₀) (u, b, h) = σ (L b) :=
      (h_lt_hyp_628 _ (hI b h_eq_hyp_5670).2).2.2.2 _ (linear_recurrence_prop_lem_94 S h (hI b h_eq_hyp_5670).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b h_eq_hyp_5670).1).1.injOn (mem_univ _) (mem_univ _) ((matrix_eq_zero_lem_168 b h_eq_hyp_5670).trans h1.symm)
  have h_mem_hyp_1720 : ContinuousOn J (Ioo x₀ c') := fun b hb =>
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr' ((h_step_hyp_13894 b hb).mono fun _ h => h.symm))
  set b₁ := (x₀ + c') / 2 with h_step_hyp_25416
  have hb₁ : b₁ ∈ Ioo x₀ c' := ⟨by rw [h_step_hyp_25416]; linarith, by rw [h_step_hyp_25416]; linarith⟩
  set v := J b₁
  have core_arithmetic_eq_lem_15176 : ∀ b ∈ Ioo x₀ c', S.Y v (u, b, h) = σ (L b) := fun b hb => by
    rw [show v = J b from isPreconnected_Ioo.constant h_mem_hyp_1720 hb₁ hb]; exact matrix_eq_zero_lem_168 b hb
  have h_step_hyp_23160 : IsTendstoEqPred6 S u z v := by
    have hlim : Tendsto (σ ∘ L) (𝓝 x₀) (𝓝 z.2) := by
      have := (h_cont_hyp_160.continuousAt (h_step_hyp_12358.mem_nhds hN)).tendsto.comp (hLc.tendsto x₀)
      rwa [h_step_hyp_25610] at this
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h_lt_hyp_138] with b hb
    exact (core_arithmetic_eq_lem_15176 b hb).symm
  have huniq : ∀ v', IsTendstoEqPred6 S u z v' → v' = v := fun v' hv' => by
    obtain ⟨b, hb, h_eq_hyp_5670⟩ := ((hv'.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))).and
      (Ioo_mem_nhdsGT h_lt_hyp_138)).exists
    have h1 : S.Y v' (u, b, h) = σ (L b) :=
      (h_lt_hyp_628 _ (hI b h_eq_hyp_5670).2).2.2.2 _ (linear_recurrence_prop_lem_94 S h (hI b h_eq_hyp_5670).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b h_eq_hyp_5670).1).1.injOn (mem_univ _) (mem_univ _) (h1.trans (core_arithmetic_eq_lem_15176 b h_eq_hyp_5670).symm)
  refine ⟨⟨v, h_step_hyp_23160, huniq⟩, fun v₀ hv₀ => ?_⟩
  obtain rfl := huniq v₀ hv₀
  
  filter_upwards [Ioo_mem_nhdsGT h_lt_hyp_138] with b hb
  have hK : ∀ x ∈ Icc (x₀ - ρ / 2) b, L x ∈ N := fun x hx => h_le_hyp_12874 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hb.2, min_le_right c (x₀ + ρ / 2)])
  have h_eventually_hyp_102 : ∀ᶠ p in 𝓝 (u, h), ∀ x ∈ Icc (x₀ - ρ / 2) b, (p.1, (⟨x, p.2⟩ : ℂ)) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (((continuous_fst.comp continuous_fst).prodMk (linear_recurrence_eq_of_cont_lem_6.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).tendsto ((u, h), x)).eventually
        (h_step_hyp_12358.mem_nhds (hK x hx))
  
  have h_step_hyp_47926 : ∀ t, MatrixLinearNs2330 u b t := (hI b hb).1
  have hw₁ : ∀ᶠ w in 𝓝 (u, z), ∀ x ∈ Icc (x₀ - ρ / 2) b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N :=
    (((continuous_fst.prodMk (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).tendsto
      (u, z))).eventually h_eventually_hyp_102
  have hw₂ : ∀ᶠ w in 𝓝 (u, z), ∀ t, MatrixLinearNs2330 w.1 b t :=
    ((continuous_fst.prodMk continuous_const).tendsto (u, z)).eventually (S.line u b h h_step_hyp_47926).2.2
  have hw₃ : ∀ᶠ w in 𝓝 (u, z), S.Y v (w.1, b, w.2.1.im) ∈ ball z.2 ε := by
    have hY : ContinuousAt (fun w : Plane k d × ℂ × ℂ => S.Y v (w.1, b, w.2.1.im)) (u, z) :=
      ((S.line u b h h_step_hyp_47926).2.1 v).comp (f := fun w : Plane k d × ℂ × ℂ => (w.1, b, w.2.1.im)) (by fun_prop)
    refine hY.eventually (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_eq_norm]
    change ‖S.Y v (u, b, h) - z.2‖ < ε
    rw [core_arithmetic_eq_lem_15176 b hb]; linarith [(h_lt_hyp_628 _ (hI b hb).2).2.2.1]
  have hw₄ : ∀ᶠ w in 𝓝 (u, z), w.2.2 ∈ ball z.2 ε ∧ w.2.1.re ∈ Ioo (x₀ - ρ / 2) b := by
    have hc₂ : Continuous fun w : Plane k d × ℂ × ℂ => (w.2.2, w.2.1.re) := by fun_prop
    have := (hc₂.tendsto (u, z)).eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (z.2, z.1.re) ∈ ball z.2 ε ×ˢ Ioo (x₀ - ρ / 2) b from ⟨mem_ball_self hε, by linarith, hb.1⟩))
    exact this
  filter_upwards [hw₁, hw₂, hw₃, hw₄] with w hwt hwr hwy ⟨core_arithmetic_exists_lem_718, hwl, hwb⟩ _ v' hv'
  
  have h_step_hyp_34394 := (linear_recurrence_eventually_lem C.val_fld_6602 hk w.1 w.2.1.re).filter_mono
    (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  filter_upwards [h_step_hyp_34394, Ioo_mem_nhdsGT hwb, hv'.eventually (isOpen_ball.mem_nhds core_arithmetic_exists_lem_718)] with b' h_step_hyp_49060 h_step_hyp_18064 h_submodule_mem_hyp_48
  have h_step_hyp_21568 : ∀ x ∈ Icc b' b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N := fun x hx =>
    hwt x ⟨by linarith [hx.1, h_step_hyp_18064.1, hwl], hx.2⟩
  have hadm : ConvexMeasureNs1540 w.1 b' b w.2.1.im := ⟨h_step_hyp_18064.2.le, fun t => ⟨h_step_hyp_49060 t, hwr t⟩, fun x hx => (h_lt_hyp_628 _ (h_step_hyp_21568 x hx)).1⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨η, h_step_hyp_33820, h_norm_hyp_88, h_le_hyp_5626, h_step_hyp_23556⟩ := S.cross w.1 b' b w.2.1.im v' hadm
  have key : ∀ x ∈ Icc b' b, ‖η x - z.2‖ < ε → η x = σ (w.1, ⟨x, w.2.1.im⟩) := fun x hx hd =>
    (h_lt_hyp_628 _ (h_step_hyp_21568 x hx)).2.2.2 _ (h_norm_hyp_88 x hx) hd
  have h_mem_hyp_3858 : b' ∈ Icc b' b := ⟨le_rfl, h_step_hyp_18064.2.le⟩
  have h_ne_zero_hyp_1932 : b ∈ Icc b' b := ⟨h_step_hyp_18064.2.le, le_rfl⟩
  have hstart : ‖η b' - z.2‖ < ε / 2 := by
    have hd : ‖η b' - z.2‖ < ε := by rw [h_le_hyp_5626]; simpa [dist_eq_norm] using h_submodule_mem_hyp_48
    rw [key b' h_mem_hyp_3858 hd]; exact (h_lt_hyp_628 _ (h_step_hyp_21568 b' h_mem_hyp_3858)).2.2.1
  have IsTensorLiouvillePropPred10 : ‖η b - z.2‖ < ε := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc h_step_hyp_18064.2.le ((h_step_hyp_33820.sub continuousOn_const).norm)
      (show 3 * ε / 4 ∈ Icc ‖η b' - z.2‖ ‖η b - z.2‖ from ⟨by linarith, by linarith⟩)
    have h_norm_hyp_114 : ‖η x - z.2‖ = 3 * ε / 4 := hxv
    have hxd : ‖η x - z.2‖ < ε := by linarith
    have h1 := (h_lt_hyp_628 _ (h_step_hyp_21568 x hx)).2.2.1
    rw [← key x hx hxd] at h1
    linarith
  have h1 : S.Y (S.M w.1 b' b w.2.1.im v') (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) := by
    rw [← h_step_hyp_23556]; exact key b h_ne_zero_hyp_1932 IsTensorLiouvillePropPred10
  have h2 : S.Y v (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) :=
    (h_lt_hyp_628 _ (h_step_hyp_21568 b h_ne_zero_hyp_1932)).2.2.2 _ (linear_recurrence_prop_lem_94 S _ hwr _) (by simpa [dist_eq_norm] using hwy)
  exact (S.line w.1 b w.2.1.im hwr).1.injOn (mem_univ _) (mem_univ _) (h1.trans h2.symm)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
