module

public import Proofs.Measure.MeasureIntegrableIntegralDefs6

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
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem AuxNs17.aux_lem_188 {w : ℝ → ℝ} (hw : AuxNs17 w) (C : ℝ) : AuxNs17 fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem AuxNs17.aux_decl_448 {w : ℝ → ℝ} (hw : AuxNs17 w) {k : ℝ} (hk : 0 < k) : AuxNs17 fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem AuxNs17.integrable_lem_24 {v w : ℝ → ℝ} (hw : AuxNs17 w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h_step_41314 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have aux_sym_3679 : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have aux_sym_3399 : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (h_step_41314.trans (le_of_lt ha))) ha₀
  refine (aux_sym_3679.union aux_sym_3399).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [aux_sym_7861 L]

theorem integrable_iff_lem (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem aux_lem_2541 (x : aux_sym_6440 L) : AuxNs17 fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrable_fld⟩
  have := tendsto_nhds_lem_204 x.anti
  rwa [x.bot, val_bot] at this

theorem aux_lem_25181 (x : aux_sym_6440 L) : AuxNs17 fun a => aux_sym_127 L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrable_iff_lem _).1 x.integrable_fld_2⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_nhds_lem_146 mono).const_sub (aux_sym_127 L)
  rwa [top, aux_sym_127, sub_self] at this

def iInfDef_6 (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem of_eventually_filter_lem_43 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s) {u w : ℝ → ℝ} (hu : AuxNs17 u)
    (hw : AuxNs17 w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, aux_sym_127 L - val (s (-a)) ≤ w a) :
    AuxNs639 s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine aux_eq_lem_10454 (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (aux_sym_5520 (le_iSup s (-a))) _
  bot := aux_eq_lem_16269 (ge_of_tendsto hu.lim (hi.mono fun a ha => (aux_sym_5520 (iInf_le s a)).trans ha))
  integrable_fld := hu.integrable_lem_24 (fun _ _ h => aux_sym_5520 (anti h)) (fun _ => aux_sym_10201 _) hi
  integrable_fld_2 := (integrable_iff_lem fun a => aux_sym_127 L - val (s a)).2 <|
    hw.integrable_lem_24 (fun _ _ h => sub_le_sub_left (aux_sym_5520 (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (aux_sym_630 _)) lo

theorem of_eventually_filter_lem_38 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s) (x y : aux_sym_6440 L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : AuxNs639 s :=
  of_eventually_filter_lem_43 anti left ((aux_lem_2541 x).aux_decl_448 hk) ((aux_lem_25181 y).aux_decl_448 hk) (hi.mono fun _ h => aux_sym_5520 h)
    (lo.mono fun _ h => sub_le_sub_left (aux_sym_5520 h) _)

theorem of_eventually_filter_lem_35 {s : ℝ → L} (anti : Antitone s) (left : iInfDef_6 s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : AuxNs639 s :=
  of_eventually_filter_lem_43 anti left .aux_sym_256 .aux_sym_256 (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, aux_sym_127, sub_self])

theorem of_eventually_nhds_lem_2 {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : iInfDef_6 s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem eventually_nhds_iff_lem_2 (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem aux_lem_27545 (x : aux_sym_6440 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem aux_lem_24208 (x : aux_sym_6440 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem i_inf_eq_lem_17 (x : aux_sym_6440 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem of_eventually_filter_lem_30 (x : aux_sym_6440 L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    AuxNs639 fun a => x.step (g a) := by
  refine of_eventually_filter_lem_38 (x.anti.comp_monotone mono) (fun a => aux_lem_27545 x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end aux_sym_4249.AuxNs4732
