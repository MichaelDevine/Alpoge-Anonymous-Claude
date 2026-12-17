module

public import Proofs.Measure.MeasurableMeasureIntegrableLe14

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_6837 (x y : aux_sym_6440 L) (a b : ℝ) :
    aux_decl_825 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := aux_decl_825 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, aux_eq_lem_4120, aux_eq_lem_1601] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_lem_20 (x y : aux_sym_6440 L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => AuxStruct315.aux_sym_5520 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    AuxStruct315.aux_sym_5520 (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem integral_ennreal_lem_6 (x y : aux_sym_6440 L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂aux_decl_825 x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := aux_decl_825 x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← aux_eq_lem_6837]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem aux_lem_12269 (x y : aux_sym_6440 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (aux_decl_825 x y) :=
  (aux_lem_11108 x y).sub (aux_lem_1879 x y)

theorem integrable_lem_37 (x y : aux_sym_6440 L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (aux_decl_825 x y) :=
  (((aux_lem_12269 x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem integral_ennreal_lem_2 (x y : aux_sym_6440 L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂aux_decl_825 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂aux_decl_825 x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_lem_37 x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_lem_19 (x y : aux_sym_6440 L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_lem_20 x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => aux_le_lem_9282 _ _), integral_ennreal_lem_6, ← integral_ennreal_lem_2]
  exact ENNReal.ofReal_lt_top

theorem aux_le_lem_9860 (x y : aux_sym_6440 L) (r : ℝ) : 0 ≤ aux_sym_3447 x y r := integral_nonneg fun _ => aux_le_lem_9282 _ _

theorem ennreal_eq_lem_6 (x y : aux_sym_6440 L) (r : ℝ) :
    ENNReal.ofReal (aux_sym_3447 x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_lem_19 x y r) (.of_forall fun _ => aux_le_lem_9282 _ _)

theorem aux_sym_9886 (x y : aux_sym_6440 L) (r : ℝ) : aux_sym_3447 x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂aux_decl_825 x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (aux_le_lem_9860 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [ennreal_eq_lem_6, integral_ennreal_lem_6]
  exact (integral_ennreal_lem_2 x y r).symm

theorem aux_lem_19822 (x y : aux_sym_6440 L) : Antitone (aux_sym_3447 x y) := fun r r' h =>
  integral_mono (integrable_lem_19 x y r') (integrable_lem_19 x y r) fun a =>
    aux_le_lem_9646 _ (y.anti (sub_le_sub_left h a))

theorem integral_ennreal_eq_lem_12 (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_lem_80 (x y : aux_sym_6440 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (aux_decl_825 x y) :=
  (aux_lem_12269 x y).pos_part.integrable_sq.div_const 2

theorem integral_ennreal_lem_7 (x y : aux_sym_6440 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (aux_sym_3447 x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂aux_decl_825 x y) := by
  simp only [ennreal_eq_lem_6, integral_ennreal_lem_6]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_lem_80 x y) (.of_forall fun p => by positivity)]
  simp only [integral_ennreal_eq_lem_12]

theorem integrable_lem_15 (x y : aux_sym_6440 L) : IntegrableOn (aux_sym_3447 x y) (Ioi 0) := by
  refine ⟨(aux_lem_19822 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (aux_le_lem_9860 x y)), integral_ennreal_lem_7]
  exact ENNReal.ofReal_lt_top

theorem integral_eq_lem_102 (x y : aux_sym_6440 L) :
    ∫ r in Ioi (0:ℝ), aux_sym_3447 x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂aux_decl_825 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (aux_le_lem_9860 x y)) (integral_nonneg fun p => by positivity),
    ← integral_ennreal_lem_7, ofReal_integral_eq_lintegral_ofReal (integrable_lem_15 x y) (.of_forall (aux_le_lem_9860 x y))]

theorem integral_eq_lem_51 (x y : aux_sym_6440 L) :
    integralDef_9 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), aux_sym_3447 x y r) + ∫ r in Ioi (0:ℝ), aux_sym_3447 y x r) := by
  rw [integralDef_9, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _))),
    integral_add (integrable_lem_15 x y) (integrable_lem_15 y x)]

theorem integral_eq_lem_76 (x y : aux_sym_6440 L) : integralDef_9 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂aux_decl_825 x y := by
  have int := integrable_lem_80 y x
  rw [aux_eq_lem_4314 x y] at int
  have aux_sym_3811 : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (aux_decl_825 x y) := int.comp_measurable measurable_swap
  rw [integral_eq_lem_51, integral_eq_lem_102, integral_eq_lem_102, aux_eq_lem_4314 x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_lem_80 x y) aux_sym_3811, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end aux_sym_4249.AuxNs2919
