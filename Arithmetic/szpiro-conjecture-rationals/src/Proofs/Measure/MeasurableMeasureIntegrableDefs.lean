module

public import Proofs.Measure.MeasurableMeasureIntegrableLe14

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace aux_sym_4249.AuxNs6200

structure AuxNs224 (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def auxDef_14205 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem aux_eq_lem_1642 {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : auxDef_14205 e h = a := by
  rw [auxDef_14205, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AuxNs224
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AuxNs224 E e) (t : ℝ) : e t ≤ E :=
  let ⟨a, ha⟩ := p.low
  (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem aux_sym_189 (p : AuxNs224 E e) (t : ℝ) : 0 ≤ e t :=
  let ⟨b, hb⟩ := p.high
  (hb _ (le_max_right t b)).ge.trans (p.anti (le_max_left t b))

theorem aux_le_lem_8474 (p : AuxNs224 E e) : 0 ≤ E := (p.aux_sym_189 0).trans (p.le 0)

theorem aux_iff_lem_2106 (p : AuxNs224 E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ auxDef_14205 e h ↔ h ≤ e t := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  have bdd : BddAbove {t | h ≤ e t} := ⟨b, fun s hs => le_of_not_gt fun hbs =>
    hh.1.not_ge (le_of_le_of_eq hs (hb s hbs.le))⟩
  have ne : {t | h ≤ e t}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  refine ⟨fun ht => ?_, fun ht => le_csSup bdd ht⟩
  obtain ⟨ε, hε, aux_sym_3679⟩ := p.left (auxDef_14205 e h)
  obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (auxDef_14205 e h) hε)
  exact (le_of_le_of_eq hs (aux_sym_3679 s ⟨lt, le_csSup bdd hs⟩)).trans (p.anti ht)

theorem aux_lem_11726 (p : AuxNs224 E e) : AntitoneOn (auxDef_14205 e) (Ioc 0 E) := fun _ h₁ _ h₂ le =>
  (p.aux_iff_lem_2106 h₁ _).2 (le.trans ((p.aux_iff_lem_2106 h₂ _).1 le_rfl))

theorem measurable_measure_lem (p : AuxNs224 E e) : AEMeasurable (auxDef_14205 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.aux_lem_11726

theorem aux_sym_385 (p : AuxNs224 E e) : ∃ C, ∀ h ∈ Ioc 0 E, |auxDef_14205 e h| ≤ C := by
  obtain ⟨a, ha⟩ := p.low
  obtain ⟨b, hb⟩ := p.high
  refine ⟨max |a| |b|, fun h hh => abs_le_max_abs_abs ?_ ?_⟩
  · exact (p.aux_iff_lem_2106 hh a).2 (hh.2.trans_eq (ha a le_rfl).symm)
  · exact le_of_not_ge fun le => hh.1.not_ge (((p.aux_iff_lem_2106 hh b).1 le).trans_eq (hb b le_rfl))

theorem integrable_lem_7 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    IntegrableOn (fun h => auxDef_14205 e h * auxDef_14205 e' h) (Ioc 0 E) := by
  obtain ⟨C, hC⟩ := p.aux_sym_385
  obtain ⟨C', hC'⟩ := p'.aux_sym_385
  refine (integrable_const (C * C')).mono' (p.measurable_measure_lem.mul p'.measurable_measure_lem).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun h hh => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem measure_lem_7 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    IntervalIntegrable (fun h => auxDef_14205 e h * auxDef_14205 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.aux_le_lem_8474).2 (p.integrable_lem_7 p')

def aux_decl_3 (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (auxDef_14205 e h, auxDef_14205 e' h)

instance : IsFiniteMeasure (aux_decl_3 E e e') := by unfold aux_decl_3; infer_instance

theorem aux_eq_lem_12794 (p : AuxNs224 E e) (p' : AuxNs224 E e') (s t : ℝ) :
    (aux_decl_3 E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have aux_sym_1413 : MeasurableSet (Ici s ×ˢ Ici t) := measurableSet_Ici.prod measurableSet_Ici
  have pre : (fun h => (auxDef_14205 e h, auxDef_14205 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hh⟩
      exact ⟨hh.1, (p.aux_iff_lem_2106 hh s).1 h₁, (p'.aux_iff_lem_2106 hh t).1 h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      have hh : h ∈ Ioc 0 E := ⟨h₀, h₁.trans (p.le s)⟩
      exact ⟨⟨(p.aux_iff_lem_2106 hh s).2 h₁, (p'.aux_iff_lem_2106 hh t).2 h₂⟩, hh⟩
  rw [measureReal_def, aux_decl_3, Measure.map_apply_of_aemeasurable (p.measurable_measure_lem.prodMk p'.measurable_measure_lem) aux_sym_1413,
    Measure.restrict_apply' measurableSet_Ioc, pre, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (le_min (p.aux_sym_189 s) (p'.aux_sym_189 t))]

theorem integrable_lem_68 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (aux_decl_3 E e e') :=
  (integrable_map_measure (by fun_prop) (p.measurable_measure_lem.prodMk p'.measurable_measure_lem)).2 (p.integrable_lem_7 p')

theorem integral_eq_lem_42 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    ∫ z, z.1 * z.2 ∂aux_decl_3 E e e' = ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h := by
  rw [aux_decl_3, integral_map (p.measurable_measure_lem.prodMk p'.measurable_measure_lem) (by fun_prop),
    intervalIntegral.integral_of_le p.aux_le_lem_8474]

theorem integral_lem_2 (aux_sym_9551 : AuxNs224 E e) (pe' : AuxNs224 E e') (pf : AuxNs224 F f) (pf' : AuxNs224 F f')
    (aux_sym_6909 : AuxNs224 G g) (h_step_48701 : AuxNs224 G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, auxDef_14205 g h * auxDef_14205 g' h =
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) + ∫ h in (0 : ℝ)..F, auxDef_14205 f h * auxDef_14205 f' h := by
  have sum : aux_decl_3 G g g' = aux_decl_3 E e e' + aux_decl_3 F f f' := aux_sym_6440.eq_of_measure_lem_8 fun s t => by
    rw [measureReal_add_apply, aux_sym_6909.aux_eq_lem_12794 h_step_48701, aux_sym_9551.aux_eq_lem_12794 pe', pf.aux_eq_lem_12794 pf', h]
  rw [← aux_sym_6909.integral_eq_lem_42 h_step_48701, ← aux_sym_9551.integral_eq_lem_42 pe', ← pf.integral_eq_lem_42 pf', sum,
    integral_add_measure (aux_sym_9551.integrable_lem_68 pe') (pf.integrable_lem_68 pf')]

theorem integral_lem_9 (aux_sym_9551 : AuxNs224 E e) (pf : AuxNs224 F f) (aux_sym_6909 : AuxNs224 G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, auxDef_14205 g h * auxDef_14205 g h =
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) + ∫ h in (0 : ℝ)..F, auxDef_14205 f h * auxDef_14205 f h := by
  refine integral_lem_2 aux_sym_9551 aux_sym_9551 pf pf aux_sym_6909 aux_sym_6909 fun s t => ?_
  rcases le_total s t with st | st
  · rw [min_eq_right (aux_sym_6909.anti st), min_eq_right (aux_sym_9551.anti st), min_eq_right (pf.anti st), h]
  · rw [min_eq_left (aux_sym_6909.anti st), min_eq_left (aux_sym_9551.anti st), min_eq_left (pf.anti st), h]

theorem eq_zero_of_integral_lem (p : AuxNs224 E e) (h : ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.aux_le_lem_8474, setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => mul_self_nonneg _) (p.integrable_lem_7 p)] at h
  have null : ∀ a b, 0 ≤ a → b ≤ E → (∀ r ∈ Ioc a b, auxDef_14205 e r ≠ 0) → b ≤ a := fun a b ha hb ne => by
    have : volume (Ioc a b) = 0 := by
      refine measure_mono_null (fun r hr => ?_) ((ae_restrict_iff' measurableSet_Ioc).1 h)
      exact fun zero => ne r hr (mul_self_eq_zero.1 (zero ⟨ha.trans_lt hr.1, hr.2.trans hb⟩))
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨fun t ht => le_antisymm (null 0 _ le_rfl (p.le t) fun r hr => ?_) (p.aux_sym_189 t), fun t ht => ?_⟩
  · exact (ht.trans_le ((p.aux_iff_lem_2106 ⟨hr.1, hr.2.trans (p.le t)⟩ t).2 hr.2)).ne'
  · obtain ⟨ε, hε, aux_sym_3679⟩ := p.left t
    rw [← aux_sym_3679 (t - ε / 2) ⟨by linarith, by linarith⟩]
    refine le_antisymm (p.le _) (null _ _ (p.aux_sym_189 _) le_rfl fun r hr zero => hr.1.not_ge ?_)
    exact (p.aux_iff_lem_2106 ⟨(p.aux_sym_189 _).trans_lt hr.1, hr.2⟩ _).1 (by rw [zero]; linarith)

theorem integral_lem_12 (p : AuxNs224 E e) (p' : AuxNs224 E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * auxDef_14205 e h - auxDef_14205 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) +
      (∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h := by
  have i₁ := (p.measure_lem_7 p).const_mul (c ^ 2)
  have i₂ := p'.measure_lem_7 p'
  have i₃ := (p.measure_lem_7 p').const_mul (2 * c)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i₁ i₂, ← intervalIntegral.integral_sub (i₁.add i₂) i₃]
  exact intervalIntegral.integral_congr fun h _ => by ring

theorem integral_le_lem_9 (p : AuxNs224 E e) (p' : AuxNs224 E e') :
    (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h) * ∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h := by
  have := discrim_le_zero (a := ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, auxDef_14205 e h * auxDef_14205 e' h) (c := ∫ h in (0 : ℝ)..E, auxDef_14205 e' h * auxDef_14205 e' h)
    fun c => by
      have nonneg : 0 ≤ ∫ h in (0 : ℝ)..E, (c * auxDef_14205 e h - auxDef_14205 e' h) ^ 2 :=
        intervalIntegral.integral_nonneg p.aux_le_lem_8474 fun _ _ => sq_nonneg _
      rw [p.integral_lem_12 p'] at nonneg
      linarith
  rw [discrim] at this
  linarith

end AuxNs224
end aux_sym_4249.AuxNs6200
