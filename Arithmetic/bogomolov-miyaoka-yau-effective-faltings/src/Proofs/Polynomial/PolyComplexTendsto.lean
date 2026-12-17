import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open AuxNs5779

variable {k D : ℕ}

private lemma eval_sum_of_complex_lem_2 (u : AuxNs1909 k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : AuxStruct7 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [AuxNs1909.F, eval_finsetSum]

private lemma complex_continuous_lem_19 : Continuous fun w : AuxNs1909 k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [eval_sum_of_complex_lem_2]
  fun_prop

private lemma complex_eventually_le_lem_8 (hp : aux_decl_857) (hk : 0 < k) (u₀ : AuxNs1909 k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have h_step_42453 := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : AuxNs1909 k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, h_step_42453] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma aux_eq_lem_10119 (hc : auxDef_5234) (hk : 0 < k) (S : Frame k D) (u : AuxNs1909 k D) (a b h : ℝ)
    (hadm : aux_sym_7570 u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, aux_sym_8954 u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, aux_sym_8976, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have h_step_35417 : aux_sym_7570 u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk h_step_35417).2.1 h hle fun x hx t _ => hreg x hx t]
  exact aux_sym_8976 a b h_step_35417

private lemma complex_le_lem_22 {u₀ : AuxNs1909 k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (h_step_26491 : AuxNs435 u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, aux_sym_7472, aux_sym_2720⟩ := h_step_26491
  obtain ⟨h1, h2⟩ := aux_sym_7472 t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := aux_sym_2720 T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have aux_sym_3668 := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨h_step_48525, h2'⟩ := aux_sym_7472 t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma eventually_nhds_eq_of_complex_lem_13 (aux_sym_6589 : eventuallyNhdsDef_3) (hc : auxDef_5234) (hk : 0 < k) (S : Frame k D)
    (u₀ : AuxNs1909 k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.aux_sym_5632 univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.aux_sym_5632 univ → ∀ v, complexTendstoNhdsDef_2 S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, h_step_25479⟩ := aux_sym_6589 k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, h_step_32617⟩ :=
    ((h_step_25479 v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, h_step_32617.1⟩
  have aux_sym_8919 : ∀ᶠ w : AuxNs1909 k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, aux_sym_8919, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw h_step_34956 h_step_27576 hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT h_step_34956.2)).exists
  have aux_sym_3753 : S.M w.1 b' b w.2.1.im = 1 := aux_eq_lem_10119 hc hk S w.1 b' b _ hadm fun x hx t => h_step_27576 ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, h_step_34956.1, h_step_32617.2])
  rw [aux_sym_3753] at hM
  simpa using hM

theorem aux_lem_1429 : auxDef_2524 := by
  intro aux_sym_3265 aux_sym_5951 k d n Q u₀ L a β h_step_26491
  have hk := Q.pos
  have h_step_3455 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.aux_sym_5632 univ → x.2 i' ∈ x.1.aux_sym_5632 univ → ∀ v v', complexTendstoNhdsDef_2 Q.S x.1 (x.2 i) v →
        complexTendstoNhdsDef_2 Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : AuxNs3673 k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have h_step_40871 : Continuous fun x : AuxNs3673 k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := h_step_26491.2 i
      obtain ⟨δ, hδ, h_step_13266⟩ := complex_le_lem_22 h_step_26491.1 ht (hβ ▸ hs)
      rw [← hβ] at h_step_13266
      obtain ⟨v₀, hv₀⟩ := eventually_nhds_eq_of_complex_lem_13 aux_sym_5951 aux_sym_3265.aux_sym_7662 hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (complex_eventually_le_lem_8 aux_sym_3265.aux_sym_10737 hk u₀.1 _ δ h_step_13266)
      have h_step_30309 : Tendsto (fun x : AuxNs3673 k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact h_step_40871.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, h_step_30309.eventually hv₀] with x hx hx' _ _ hc hc' v v' aux_sym_6589 hv'
      rw [hx hc v aux_sym_6589, hx' hc' v' hv']
    · have hcont : Continuous fun x : AuxNs3673 k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        complex_continuous_lem_19.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, h_step_27215⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => h_step_3455 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, aux_sym_6589, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', h_step_27215 u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' aux_sym_6589 hv']

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
