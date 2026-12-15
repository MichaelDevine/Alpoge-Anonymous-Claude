module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1768
variable {n : Measure ℝ} [IsFiniteMeasure n]

theorem convex_measure_le_of_integrable_integral_lem_2 {g : ℝ → ℝ} (hg : Integrable g n)
    (h : ∀ s t, s ≤ t → 0 ≤ ∫ x in Ioc s t, g x ∂n) :
    0 ≤ᵐ[n] g := by
  have h_card_eq_hyp_50 : ∀ a b, a ≤ b → 0 ≤ ∫ x in Icc a b, g x ∂n := by
    intro a b hab
    have hk (k : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := k)
    have hI : (⋂ k : ℕ, Ioc (a - 1 / ((k : ℝ) + 1)) b) = Icc a b := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_Icc]
      refine ⟨fun hx => ⟨le_of_not_gt fun hxa => (exists_nat_one_div_lt (sub_pos.2 hxa)).elim
        fun k hk => by linarith [(hx k).1], (hx 0).2⟩,
        fun hx k => ⟨by linarith [hx.1, hk k], hx.2⟩⟩
    have hlim := tendsto_setIntegral_of_antitone
      (s := fun k : ℕ => Ioc (a - 1 / ((k : ℝ) + 1)) b) (fun _ => measurableSet_Ioc)
      (fun i j hij => Ioc_subset_Ioc_left (by gcongr)) ⟨0, hg.integrableOn⟩
    rw [hI] at hlim
    exact ge_of_tendsto' hlim fun k => h _ _ (by linarith [hk k])
  filter_upwards [(Besicovitch.vitaliFamily n).ae_tendsto_average hg.locallyIntegrable] with x hx
  refine ge_of_tendsto (hx.comp (Besicovitch.tendsto_filterAt n x)) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, Real.closedBall_eq_Icc, setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (h_card_eq_hyp_50 _ _ (by linarith))

def propIndicator (n : Measure ℝ) [IsFiniteMeasure n] {S : Set ℝ} (hS : MeasurableSet S) : Lp ℝ 2 n :=
  indicatorConstLp 2 hS (measure_ne_top n S) 1

theorem closed_integral_le_of_measurable_lem {S : Set ℝ} (hS : MeasurableSet S) (g : Lp ℝ 2 n) :
    ⟪propIndicator n hS, g⟫_ℝ = ∫ x in S, g x ∂n :=
  L2.inner_indicatorConstLp_one hS _ g

theorem convex_measure_prop_of_closed_lem_2 {C : Set (Lp ℝ 2 n)} (hc : IsClosed C) (matrix_linear_le_lem_250 : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C)
    (supp_deg_mem_lem : ∀ (c : ℝ≥0), ∀ f ∈ C, (c : ℝ) • f ∈ C)
    (hI : ∀ s t, s ≤ t → propIndicator n (measurableSet_Ioc (a := s) (b := t)) ∈ C) {f : Lp ℝ 2 n}
    (hf : 0 ≤ᵐ[n] f) :
    f ∈ C := by
  by_contra hfC
  obtain ⟨L, u, h_ne_zero_hyp_538, huf⟩ := geometric_hahn_banach_closed_point
    (fun a ha b hb s t hs ht _ => matrix_linear_le_lem_250 _ (supp_deg_mem_lem ⟨s, hs⟩ a ha) _ (supp_deg_mem_lem ⟨t, ht⟩ b hb)) hc hfC
  have hu : 0 < u := by simpa using h_ne_zero_hyp_538 _ (supp_deg_mem_lem 0 _ (hI 0 0 le_rfl))
  have hle : ∀ c ∈ C, L c ≤ 0 := fun c h_eq_zero_hyp_128 => not_lt.1 fun hpos =>
    (h_ne_zero_hyp_538 _ (supp_deg_mem_lem ⟨u / L c, (div_pos hu hpos).le⟩ c h_eq_zero_hyp_128)).ne
      (by rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ _ hpos.ne')
  set g := (InnerProductSpace.toDual ℝ (Lp ℝ 2 n)).symm L
  have h_ideal_mem_hyp_64 : ∀ x, L x = ⟪g, x⟫_ℝ := fun x => InnerProductSpace.toDual_symm_apply.symm
  have hg : 0 ≤ᵐ[n] fun x => -g x :=
    convex_measure_le_of_integrable_integral_lem_2 ((Lp.memLp g).integrable one_le_two).neg fun s t hst => by
      simpa [h_ideal_mem_hyp_64, real_inner_comm _ g, closed_integral_le_of_measurable_lem, integral_neg] using hle _ (hI s t hst)
  rw [h_ideal_mem_hyp_64, L2.inner_def] at huf
  refine huf.not_ge ((integral_nonpos_of_ae ?_).trans hu.le)
  filter_upwards [hg, hf] with x h1 h2
  simp at h1 h2 ⊢
  nlinarith

def ConvexMeasureNs1540 (n : Measure ℝ) (φ : ℝ → ℝ) : Prop := MemLp φ 2 n ∧ 0 ≤ᵐ[n] φ

namespace ConvexMeasureNs1540
variable {φ ψ : ℝ → ℝ}
omit [IsFiniteMeasure n] in
theorem smul (h : ConvexMeasureNs1540 n φ) (c : ℝ≥0) : ConvexMeasureNs1540 n fun x => c * φ x :=
  ⟨h.1.const_mul _, h.2.mono fun _ hx => mul_nonneg c.2 hx⟩
omit [IsFiniteMeasure n] in
theorem core_arithmetic_prop_lem_12 (h : ConvexMeasureNs1540 n φ) (h' : ConvexMeasureNs1540 n ψ) (hle : ψ ≤ᵐ[n] φ) : ConvexMeasureNs1540 n fun x => φ x - ψ x :=
  ⟨h.1.sub h'.1, hle.mono fun _ hx => sub_nonneg.2 hx⟩
omit [IsFiniteMeasure n] in
theorem convex_measure_prop_of_measurable_lem_4 (h : ConvexMeasureNs1540 n φ) {S : Set ℝ} (hS : MeasurableSet S) : ConvexMeasureNs1540 n (S.indicator φ) :=
  ⟨h.1.indicator hS, h.2.mono fun _ hx => indicator_apply_nonneg fun _ => hx⟩
omit [IsFiniteMeasure n] in
theorem integrable_abs_integral_eq_lem (h : ConvexMeasureNs1540 n φ) (h' : ConvexMeasureNs1540 n ψ) : Integrable (fun x => φ x * ψ x) n :=
  h.1.integrable_mul h'.1
theorem integrable_supp_eq_lem (h : ConvexMeasureNs1540 n φ) : Integrable φ n := h.1.integrable one_le_two
theorem measurable_le_lem (hm : Measurable φ) (C : ℝ) (h : ∀ᵐ x ∂n, 0 ≤ φ x ∧ φ x ≤ C) : ConvexMeasureNs1540 n φ :=
  ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (h.mono fun _ hx => (Real.norm_of_nonneg hx.1).trans_le hx.2), h.mono fun _ hx => hx.1⟩
theorem const {c : ℝ} (hc : 0 ≤ c) : ConvexMeasureNs1540 n fun _ => c := ⟨memLp_const c, ae_of_all _ fun _ => hc⟩
end ConvexMeasureNs1540

theorem integral_le_lem_58 {lo hi δ ε : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (matrix_linear_le_lem_250 : ∀ φ ψ χ, ConvexMeasureNs1540 n φ → ConvexMeasureNs1540 n ψ → ConvexMeasureNs1540 n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ t ∈ Icc lo hi, ∀ ψ, ConvexMeasureNs1540 n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ ε * ∫ x, ψ x ∂n)
    {ψ : ℝ → ℝ} (hψ : ConvexMeasureNs1540 n ψ) : F ψ ≤ ε * ∫ x, ψ x ∂n := by
  have key (m : ℕ) : ∀ ψ, ConvexMeasureNs1540 n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ≤ lo + m * δ) →
      F ψ ≤ ε * ∫ x, ψ x ∂n := by
    induction m with
    | zero =>
      intro ψ hψ hsup
      refine hloc lo ⟨le_rfl, hlo⟩ ψ hψ ?_
      filter_upwards [hs, hsup] with x hx h0 coeff_ne_zero_of_val_lem
      exact ⟨by linarith [hx.1], by simpa using h0 coeff_ne_zero_of_val_lem⟩
    | succ m ih =>
      intro ψ hψ hsup
      have hS : MeasurableSet (Iic (lo + m * δ)) := measurableSet_Iic
      have h1 := ih _ (hψ.convex_measure_prop_of_measurable_lem_4 hS) (ae_of_all _ fun x hx => (indicator_apply_ne_zero.1 hx).1)
      have h2 := hloc (min (lo + (m + 1) * δ) hi)
        ⟨le_min (le_add_of_nonneg_right (by positivity)) hlo, min_le_right _ _⟩ _
        (hψ.convex_measure_prop_of_measurable_lem_4 hS.compl) (by
          filter_upwards [hs, hsup] with x hx h0 coeff_ne_zero_of_val_lem
          obtain ⟨hxS, coeff_ne_zero_of_val_lem⟩ := indicator_apply_ne_zero.1 coeff_ne_zero_of_val_lem
          exact ⟨by linarith [min_le_left (lo + (m + 1) * δ) hi, not_le.1 hxS],
            le_min (by simpa using h0 coeff_ne_zero_of_val_lem) hx.2⟩)
      have := matrix_linear_le_lem_250 _ _ _ (hψ.convex_measure_prop_of_measurable_lem_4 hS) (hψ.convex_measure_prop_of_measurable_lem_4 hS.compl) hψ
        fun x => (indicator_self_add_compl_apply _ ψ x).symm
      simp only [integral_indicator hS, integral_indicator hS.compl] at h1 h2
      rw [← integral_add_compl hS hψ.integrable_supp_eq_lem]
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((hi - lo) / δ)
  exact key m ψ hψ (hs.mono fun x hx _ => by linarith [hx.2, (div_le_iff₀ hδ).1 hm])

theorem convex_measure_le_of_integral_lem {lo hi δ₀ C : ℝ} (hlo : lo ≤ hi) (hδ : 0 < δ₀) (hs : ∀ᵐ x ∂n, x ∈ Icc lo hi)
    (F : (ℝ → ℝ) → ℝ)
    (matrix_linear_le_lem_250 : ∀ φ ψ χ, ConvexMeasureNs1540 n φ → ConvexMeasureNs1540 n ψ → ConvexMeasureNs1540 n χ → (∀ x, χ x = φ x + ψ x) → F χ ≤ F φ + F ψ)
    (hloc : ∀ δ ∈ Ioo 0 δ₀, ∀ t ∈ Icc lo hi, ∀ ψ, ConvexMeasureNs1540 n ψ → (∀ᵐ x ∂n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) →
      F ψ ≤ C * δ * ∫ x, ψ x ∂n) {ψ : ℝ → ℝ} (hψ : ConvexMeasureNs1540 n ψ) : F ψ ≤ 0 := by
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ : ℝ => C * δ * ∫ x, ψ x ∂n).tendsto'
    0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun δ prop_fld_1140 =>
      integral_le_lem_58 hlo prop_fld_1140.1 hs F matrix_linear_le_lem_250 (hloc δ prop_fld_1140) hψ)

end PlacedTensorLiouville.ConvexMeasureNs1768
