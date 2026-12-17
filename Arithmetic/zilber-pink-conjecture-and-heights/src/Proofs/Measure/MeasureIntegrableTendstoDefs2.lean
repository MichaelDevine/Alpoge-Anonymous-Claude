module

public import Proofs.Measure.MeasureIntegrableIntegralDefs13

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4732
open AuxStruct315 aux_sym_7861

structure AuxNs17 (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem AuxNs17.aux_sym_256 : AuxNs17 fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem AuxNs17.add {u w : ℝ → ℝ} (hu : AuxNs17 u) (hw : AuxNs17 w) : AuxNs17 fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem AuxNs17.aux_lem_188 {w : ℝ → ℝ} (hw : AuxNs17 w) (C : ℝ) : AuxNs17 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem AuxNs17.aux_decl_448 {w : ℝ → ℝ} (hw : AuxNs17 w) {k : ℝ} (hk : 0 < k) : AuxNs17 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem AuxNs17.integrable_lem_24 {v w : ℝ → ℝ} (hw : AuxNs17 w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, h_step_44597, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (h_step_44597.trans ha.le)) ha0

variable {L : Type*} [aux_sym_7861 L]

theorem integrable_iff_lem (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem aux_lem_2541 (x : aux_sym_6440 L) : AuxNs17 fun a => val (x.step a) :=
  ⟨by simpa [x.bot, aux_sym_7861.val_bot] using aux_sym_7861.tendsto_nhds_lem_204 x.anti, 0, x.integrable_fld⟩

theorem aux_lem_25181 (x : aux_sym_6440 L) : AuxNs17 fun a => aux_sym_127 L - val (x.step (-a)) := by
  have h := (aux_sym_7861.tendsto_nhds_lem_146 fun a b h => x.anti (neg_le_neg h)).const_sub (aux_sym_127 L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [aux_sym_127] using h, 0,
    (integrable_iff_lem fun a => aux_sym_127 L - val (x.step a)).1 x.integrable_fld_2⟩

def iInfDef_6 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem of_eventually_filter_lem_43 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s) {u w : ℝ → ℝ}
    (hu : AuxNs17 u) (hw : AuxNs17 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, aux_sym_127 L - val (s (-a)) ≤ w a) : AuxNs639 s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrable_lem_24 (fun a b h => aux_sym_5520 (anti h)) (fun a => aux_sym_10201 _) hi, ?_⟩
  · refine aux_eq_lem_10454 (le_of_tendsto (f := fun a => aux_sym_127 L - w a)
      (by simpa using hw.lim.const_sub (aux_sym_127 L)) (lo.mono fun a h => ?_))
    linarith [aux_sym_5520 (le_iSup s (-a))]
  · exact aux_eq_lem_16269 (ge_of_tendsto hu.lim (hi.mono fun a h => (aux_sym_5520 (iInf_le s a)).trans h))
  · exact (integrable_iff_lem fun a => aux_sym_127 L - val (s a)).2
      (hw.integrable_lem_24 (fun a b h => sub_le_sub_left (aux_sym_5520 (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (aux_sym_630 _)) lo)

theorem of_eventually_filter_lem_38 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s) (x y : aux_sym_6440 L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : AuxNs639 s :=
  of_eventually_filter_lem_43 anti left ((aux_lem_2541 x).aux_decl_448 hk) ((aux_lem_25181 y).aux_decl_448 hk)
    (hi.mono fun _ h => aux_sym_5520 h) (lo.mono fun _ h => sub_le_sub_left (aux_sym_5520 h) _)

theorem of_eventually_filter_lem_35 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : AuxNs639 s :=
  of_eventually_filter_lem_43 anti left AuxNs17.aux_sym_256 AuxNs17.aux_sym_256 (hi.mono fun _ h => by simp [h, aux_sym_7861.val_bot])
    (lo.mono fun _ h => by simp [h, aux_sym_127])

theorem of_eventually_nhds_lem_2 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : iInfDef_6 s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem eventually_nhds_iff_lem_2 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem aux_lem_27545 (x : aux_sym_6440 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem aux_lem_24208 (x : aux_sym_6440 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem i_inf_eq_lem_17 (x : aux_sym_6440 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem of_eventually_filter_lem_30 (x : aux_sym_6440 L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    AuxNs639 fun a => x.step (g a) := by
  refine of_eventually_filter_lem_38 (fun a b h => x.anti (mono h)) (fun a => aux_lem_27545 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end aux_sym_4249.AuxNs4732
