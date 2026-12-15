import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Polynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open LinearRecurrenceNs140

variable {k D : ℕ}

private lemma linear_recurrence_prop_of_sum_lem_2 (u : Plane k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : CoreArithmeticNs30 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [Plane.F, eval_finsetSum]

private lemma linear_recurrence_eq_of_cont_lem_8 : Continuous fun w : Plane k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [linear_recurrence_prop_of_sum_lem_2]
  fun_prop

private lemma separable_abs_le_lem_2 (hp : CoreArithmeticStruct388) (hk : 0 < k) (u₀ : Plane k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have h_step_hyp_47996 := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : Plane k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, h_step_hyp_47996] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma linear_recurrence_eq_lem_620 (hc : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (S : Frame k D) (u : Plane k D) (a b h : ℝ)
    (hadm : ConvexMeasureNs1540 u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, MatrixLinearNs2330 u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, polynomial_rings_le_of_mvpoly_poly_lem_152, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have h_step_hyp_40138 : ConvexMeasureNs1540 u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk h_step_hyp_40138).2.1 h hle fun x hx t _ => hreg x hx t]
  exact polynomial_rings_le_of_mvpoly_poly_lem_152 a b h_step_hyp_40138

private lemma separable_abs_le_lem {u₀ : Plane k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (h_eq_hyp_4572 : ConvexMeasureNs98 u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, core_arithmetic_prop_lem_2620, mvpoly_poly_submodule_exists_lem_6⟩ := h_eq_hyp_4572
  obtain ⟨h1, h2⟩ := core_arithmetic_prop_lem_2620 t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := mvpoly_poly_submodule_exists_lem_6 T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have matrix_linear_eq_zero_lem_508 := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨h_eq_hyp_8490, h2'⟩ := core_arithmetic_prop_lem_2620 t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma linear_recurrence_eventually_of_separable_abs_lem (core_arithmetic_eq_lem_15176 : IsLinearRecurrenceEventuallyPred6) (hc : IsLinearRecurrenceEventuallyPred4) (hk : 0 < k) (S : Frame k D)
    (u₀ : Plane k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.polynomial_rings_mem_of_has_deriv_deriv_lem univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.polynomial_rings_mem_of_has_deriv_deriv_lem univ → ∀ v, IsTendstoEqPred6 S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, h_step_hyp_28838⟩ := core_arithmetic_eq_lem_15176 k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, h_eq_hyp_5670⟩ :=
    ((h_step_hyp_28838 v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, h_eq_hyp_5670.1⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ᶠ w : Plane k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, core_arithmetic_eq_of_has_deriv_lem_2, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw h_lt_hyp_1432 h_step_hyp_31250 hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT h_lt_hyp_1432.2)).exists
  have matrix_linear_le_lem_796 : S.M w.1 b' b w.2.1.im = 1 := linear_recurrence_eq_lem_620 hc hk S w.1 b' b _ hadm fun x hx t => h_step_hyp_31250 ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, h_lt_hyp_1432.1, h_eq_hyp_5670.2])
  rw [matrix_linear_le_lem_796] at hM
  simpa using hM

theorem linear_recurrence_eq_lem_32 : IsCoreArithmeticEqPred522 := by
  intro core_arithmetic_eq_lem_7248 val_fld_3548 k d n Q u₀ L a β h_eq_hyp_4572
  have hk := Q.pos
  have h_step_hyp_3924 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.polynomial_rings_mem_of_has_deriv_deriv_lem univ → x.2 i' ∈ x.1.polynomial_rings_mem_of_has_deriv_deriv_lem univ → ∀ v v', IsTendstoEqPred6 Q.S x.1 (x.2 i) v →
        IsTendstoEqPred6 Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : LinearRecurrenceNs90 k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have h_abs_hyp_122 : Continuous fun x : LinearRecurrenceNs90 k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := h_eq_hyp_4572.2 i
      obtain ⟨δ, hδ, h_step_hyp_15028⟩ := separable_abs_le_lem h_eq_hyp_4572.1 ht (hβ ▸ hs)
      rw [← hβ] at h_step_hyp_15028
      obtain ⟨v₀, hv₀⟩ := linear_recurrence_eventually_of_separable_abs_lem val_fld_3548 core_arithmetic_eq_lem_7248.val_fld_4648 hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (separable_abs_le_lem_2 core_arithmetic_eq_lem_7248.val_fld_6602 hk u₀.1 _ δ h_step_hyp_15028)
      have h_tendsto_hyp_76 : Tendsto (fun x : LinearRecurrenceNs90 k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact h_abs_hyp_122.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, h_tendsto_hyp_76.eventually hv₀] with x hx hx' _ _ hc hc' v v' core_arithmetic_eq_lem_15176 hv'
      rw [hx hc v core_arithmetic_eq_lem_15176, hx' hc' v' hv']
    · have hcont : Continuous fun x : LinearRecurrenceNs90 k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        linear_recurrence_eq_of_cont_lem_8.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, h_scheme_hyp_26⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => h_step_hyp_3924 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', h_scheme_hyp_26 u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' core_arithmetic_eq_lem_15176 hv']

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
