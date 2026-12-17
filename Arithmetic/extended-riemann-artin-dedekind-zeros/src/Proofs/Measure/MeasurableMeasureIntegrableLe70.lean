module

public import Proofs.Measure.MeasurableMeasureIntegrableEq37

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs2919
open AuxStruct315 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_sym_7295 (x y : aux_sym_6440 L) : 0 ≤ integralDef_9 x y := Real.sqrt_nonneg _

theorem aux_lem_31931 {x y : aux_sym_6440 L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : aux_sym_3447 x y r = 0 := by
  simp [aux_sym_6440.aux_sym_3447, AuxStruct315.aux_sym_7315 (h _)]

theorem aux_eq_zero_lem_1930 (x : aux_sym_6440 L) : integralDef_9 x x = 0 := by
  rw [integralDef_9, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [aux_lem_31931 fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem aux_le_lem_1217 (x y z : aux_sym_6440 L) (r r' : ℝ) : aux_sym_3447 x z (r + r') ≤ aux_sym_3447 x y r + aux_sym_3447 y z r' := by
  have h2 := (integrable_lem_19 y z r').comp_sub_right r
  unfold aux_sym_6440.aux_sym_3447
  rw [← integral_sub_right_eq_self (fun a => AuxStruct315.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_lem_19 x y r) h2]
  refine integral_mono (integrable_lem_19 x z _) ((integrable_lem_19 x y r).add h2) fun a => ?_
  simpa only [sub_sub] using AuxStruct315.aux_le_lem_7259 (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem integral_le_lem_31 (x y z : aux_sym_6440 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), aux_sym_3447 x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), aux_sym_3447 x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), aux_sym_3447 y z r := by
  have key : ∀ (u v : aux_sym_6440 L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), aux_sym_3447 u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), aux_sym_3447 u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (aux_sym_3447 u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : aux_sym_6440 L) {c : ℝ}, 0 < c → IntegrableOn (fun r => aux_sym_3447 u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (aux_sym_3447 u v) 0 hc).2 (by
      simpa using integrable_lem_15 u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrable_lem_15 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := aux_le_lem_1217 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem aux_le_lem_9724 (x y z : aux_sym_6440 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    integralDef_9 x z ^ 2 ≤ s⁻¹ * integralDef_9 x y ^ 2 + t⁻¹ * integralDef_9 y z ^ 2 := by
  simp only [integral_eq_lem_51]
  linarith [integral_le_lem_31 x y z hs ht h, integral_le_lem_31 z y x ht hs (by linarith)]

private theorem aux_le_lem_149 {x y : aux_sym_6440 L} (h : integralDef_9 x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (aux_lem_12269 x y).integrable_sq).1 (by rw [← integral_eq_lem_76, h]; norm_num)
  have hd : aux_decl_825 x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact AuxStruct315.aux_le_lem_4638 (ENNReal.ofReal_eq_zero.1 ((aux_eq_lem_6837 x y a a).symm.trans hd))

theorem aux_eq_lem_15769 {x y : aux_sym_6440 L} (h : integralDef_9 x y = 0) : x = y :=
  aux_sym_6440.ext (funext fun a => le_antisymm (aux_le_lem_149 h a)
    (aux_le_lem_149 (by simpa only [integralDef_9, add_comm] using h) a))

theorem aux_le_lem_1051 (x y z : aux_sym_6440 L) : integralDef_9 x z ≤ integralDef_9 x y + integralDef_9 y z := by
  rcases (aux_sym_7295 x y).eq_or_lt with h0 | ha
  · simp [aux_eq_lem_15769 h0.symm, aux_eq_zero_lem_1930]
  rcases (aux_sym_7295 y z).eq_or_lt with h0 | hb
  · simp [aux_eq_lem_15769 h0.symm, aux_eq_zero_lem_1930]
  have hab := add_pos ha hb
  have key := aux_le_lem_9724 x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (integralDef_9 x y), sq (integralDef_9 y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [aux_sym_7295 x z]

theorem measurable_lem_6 (x y : aux_sym_6440 L) : Measurable fun a => aux_decl_247 (x.step a) (y.step a) := by
  simpa only [aux_eq_lem_3486, sub_zero, Pi.add_def] using (measurable_lem_20 x y 0).add (measurable_lem_20 y x 0)

private theorem ennreal_eq_lem_5 (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem integral_ennreal_lem_3 (x y : aux_sym_6440 L) :
    ∫⁻ a, ENNReal.ofReal (aux_decl_247 (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂aux_decl_825 x y := by
  have e1 := integral_ennreal_lem_6 x y 0
  have e2 := integral_ennreal_lem_6 y x 0
  have h0 := measurable_lem_20 x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [aux_eq_lem_4314, lintegral_map hm measurable_swap] at e2
  simp_rw [aux_eq_lem_3486, ennreal_eq_lem_5, ENNReal.ofReal_add (AuxStruct315.aux_le_lem_9282 _ _) (AuxStruct315.aux_le_lem_9282 _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_lem_56 (x y : aux_sym_6440 L) : Integrable fun a => aux_decl_247 (x.step a) (y.step a) := by
  exact ((integrable_lem_19 x y 0).add (integrable_lem_19 y x 0)).congr
    (.of_forall fun a => by simp [aux_eq_lem_3486])

theorem integral_eq_lem_26 (x y : aux_sym_6440 L) : ∫ a, aux_decl_247 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂aux_decl_825 x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => aux_le_lem_7355 _ _)
      (measurable_lem_6 x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), integral_ennreal_lem_3]

theorem integral_le_of_measurable_measure_lem_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integral_le_lem_29 (x y : aux_sym_6440 L) : ∫ a, aux_decl_247 (x.step a) (y.step a) ≤ √(aux_sym_127 L) * integralDef_9 x y := by
  have h := integral_le_of_measurable_measure_lem_4 (aux_lem_12269 x y).norm
  simp only [Real.norm_eq_abs, sq_abs, aux_eq_lem_11026] at h
  rw [← integral_eq_lem_76] at h
  rw [← Real.sqrt_sq (aux_sym_7295 x y), ← Real.sqrt_mul aux_sym_7861.aux_sym_505, integral_eq_lem_26]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end aux_sym_4249.AuxNs2919
