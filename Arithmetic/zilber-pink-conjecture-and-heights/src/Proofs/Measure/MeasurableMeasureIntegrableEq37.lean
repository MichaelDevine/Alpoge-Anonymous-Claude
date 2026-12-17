module

public import Proofs.Measure.MeasurableMeasureIntegrableLe66

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_6837 (x y : aux_sym_6440 L) (a b : ℝ) :
    aux_decl_825 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), aux_eq_lem_4120, aux_eq_lem_1601, rel]

theorem measurable_lem_20 (x y : aux_sym_6440 L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => aux_sym_6440.aux_sym_5520 (x.anti h)).sub <| Antitone.measurable
    fun a b h => aux_sym_6440.aux_sym_5520 (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem integral_ennreal_lem_6 (x y : aux_sym_6440 L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂aux_decl_825 x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, aux_decl_825 x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← aux_eq_lem_6837]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂aux_decl_825 x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem aux_lem_12269 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (aux_decl_825 x y) :=
  (aux_lem_11108 x y).sub (aux_lem_1879 x y)

theorem integrable_lem_37 (x y : aux_sym_6440 L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (aux_decl_825 x y) :=
  (((aux_lem_12269 x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem integral_ennreal_lem_2 (x y : aux_sym_6440 L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂aux_decl_825 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂aux_decl_825 x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_lem_37 x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrable_lem_19 (x y : aux_sym_6440 L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_lem_20 x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => aux_le_lem_9282 _ _)).2 (by simp [integral_ennreal_lem_6, ← integral_ennreal_lem_2])⟩

theorem aux_le_lem_9860 (x y : aux_sym_6440 L) (r : ℝ) : 0 ≤ aux_sym_3447 x y r :=
  integral_nonneg fun _ => aux_le_lem_9282 _ _

theorem ennreal_eq_lem_6 (x y : aux_sym_6440 L) (r : ℝ) :
    ENNReal.ofReal (aux_sym_3447 x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_lem_19 x y r) (ae_of_all _ fun _ => aux_le_lem_9282 _ _)

theorem aux_sym_9886 (x y : aux_sym_6440 L) (r : ℝ) : aux_sym_3447 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂aux_decl_825 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (aux_le_lem_9860 x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    ennreal_eq_lem_6, integral_ennreal_lem_6, integral_ennreal_lem_2]

theorem aux_lem_19822 (x y : aux_sym_6440 L) : Antitone (aux_sym_3447 x y) := fun r s h => by
  rw [aux_sym_9886, aux_sym_9886]
  exact integral_mono (integrable_lem_37 x y s) (integrable_lem_37 x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem integral_ennreal_eq_lem_12 (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_lem_80 (x y : aux_sym_6440 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (aux_decl_825 x y) :=
  (aux_lem_12269 x y).pos_part.integrable_sq.div_const 2

theorem integral_ennreal_lem_7 (x y : aux_sym_6440 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (aux_sym_3447 x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂aux_decl_825 x y) := by
  simp_rw [ennreal_eq_lem_6, integral_ennreal_lem_6]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_lem_80 x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [integral_ennreal_eq_lem_12]

theorem integrable_lem_15 (x y : aux_sym_6440 L) : IntegrableOn (aux_sym_3447 x y) (Ioi 0) :=
  ⟨(aux_lem_19822 x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (aux_le_lem_9860 x y))).2
      (by simp [integral_ennreal_lem_7])⟩

theorem integral_eq_lem_102 (x y : aux_sym_6440 L) :
    ∫ r in Ioi (0:ℝ), aux_sym_3447 x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂aux_decl_825 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (aux_le_lem_9860 x y))
    (integral_nonneg fun _ => by positivity), ← integral_ennreal_lem_7,
    ofReal_integral_eq_lintegral_ofReal (integrable_lem_15 x y) (ae_of_all _ (aux_le_lem_9860 x y))]

theorem integral_eq_lem_51 (x y : aux_sym_6440 L) :
    integralDef_9 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), aux_sym_3447 x y r) + ∫ r in Ioi (0:ℝ), aux_sym_3447 y x r) := by
  rw [integralDef_9, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (aux_le_lem_9860 x y r) (aux_le_lem_9860 y x r))),
    integral_add (integrable_lem_15 x y) (integrable_lem_15 y x)]

theorem integral_eq_lem_76 (x y : aux_sym_6440 L) : integralDef_9 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂aux_decl_825 x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (aux_decl_825 x y) :=
    ((aux_lem_1879 x y).sub (aux_lem_11108 x y)).pos_part.integrable_sq.div_const 2
  rw [integral_eq_lem_51, integral_eq_lem_102 x y, integral_eq_lem_102 y x, aux_eq_lem_4314 x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_lem_80 x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end aux_sym_4249.AuxNs2919
