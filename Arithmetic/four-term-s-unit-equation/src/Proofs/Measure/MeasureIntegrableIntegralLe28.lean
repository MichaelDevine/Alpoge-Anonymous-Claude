module

public import Proofs.Measure.MeasureIntegrableIntegralLe8
public import Proofs.Measure.MeasureIntegralFilterLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.MeasureIntegrableNs45
open aux_sym_10020 AuxStruct315 aux_sym_6440
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

private theorem aux_le_lem_7885 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hx : x.AuxNs381 R) (hy : y.AuxNs381 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    aux_sym_3447 x y r ≤ aux_sym_3447 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => aux_sym_7315 ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    aux_sym_7315 (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, aux_sym_3447, aux_sym_3447,
      ← integral_add (integrable_lem_19 x' y' r hr.le) int]
    refine integral_mono (integrable_lem_19 x y r hr.le) ((integrable_lem_19 x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using aux_le_lem_9282 _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_lem_19 x y r hr.le) (integrable_lem_19 x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using aux_le_lem_9282 _ _

private theorem integral_le_lem_33 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.AuxNs381 R)
    (hy : y.AuxNs381 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, aux_sym_3447 x y r ≤ (∫ r in Ioi 0, aux_sym_3447 x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrable_lem_15 x' y') int]
  exact setIntegral_mono_on (integrable_lem_15 x y) ((integrable_lem_15 x' y').add int) measurableSet_Ioi
    fun r hr => aux_le_lem_7885 hx hy h hr

private theorem integral_dist_eq_lem_2 (x y : aux_sym_6440 L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, aux_sym_3447 x y r) + ∫ r in Ioi 0, aux_sym_3447 y x r) := by
  have nonneg : ∀ x y : aux_sym_6440 L, 0 ≤ ∫ r in Ioi 0, aux_sym_3447 x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => aux_le_lem_9282 _ _
  rw [integral_dist_eq_lem_3, integral_add (integrable_lem_15 x y) (integrable_lem_15 y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem dist_le_lem_63 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.AuxNs381 R)
    (hy : y.AuxNs381 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [integral_dist_eq_lem_2, integral_dist_eq_lem_2]
  linarith [integral_le_lem_33 hR hx hy h, integral_le_lem_33 hR hy hx h']

theorem aux_le_lem_6382 (O S T : L) : rel S T ≤ rel (auxDef_3954 O ⊤ S) (auxDef_3954 O ⊤ T) + val O := by
  have e : rel (auxDef_3954 O ⊤ S) (auxDef_3954 O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := aux_le_lem_7259 S (T ⊔ O) T
  have h₂ := aux_le_lem_5168 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := aux_le_lem_717 T O T
  have h₄ := aux_sym_7861.aux_sym_10201 (O ⊓ T)
  rw [aux_sym_7315 le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_le_lem_53 (x y : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (aux_sym_81 O ⊤ x) (aux_sym_81 O ⊤ y) + ε := by
  have aux_sym_3679 : ∀ z : aux_sym_6440 L, ∀ᶠ R : ℝ≥0 in atTop, dist (aux_decl_133 R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_nhds_lem_256 z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((aux_sym_3679 x).and (aux_sym_3679 y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [aux_sym_7861.aux_sym_10201 O]
  have sq := dist_le_lem_63 (x' := aux_sym_81 O ⊤ (aux_decl_133 R x)) (y' := aux_sym_81 O ⊤ (aux_decl_133 R y)) R.coe_nonneg
    (of_nnreal_lem_371 x R) (of_nnreal_lem_371 y R) (fun _ _ => aux_le_lem_6382 O _ _) fun _ _ => aux_le_lem_6382 O _ _
  have bounded : dist (aux_decl_133 R x) (aux_decl_133 R y) ≤ dist (aux_sym_81 O ⊤ (aux_decl_133 R x)) (aux_sym_81 O ⊤ (aux_decl_133 R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := aux_sym_81 O ⊤ (aux_decl_133 R x)) (y := aux_sym_81 O ⊤ (aux_decl_133 R y))) hε.le
    linarith [add_sq (dist (aux_sym_81 O ⊤ (aux_decl_133 R x)) (aux_sym_81 O ⊤ (aux_decl_133 R y))) (ε / 5)]
  have aux_sym_10973 : ∀ z z' : aux_sym_6440 L, dist (aux_sym_81 O ⊤ z) (aux_sym_81 O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (aux_lem_28523 O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (aux_decl_133 R x) (aux_decl_133 R y) y
  have h₂ := dist_triangle4 (aux_sym_81 O ⊤ (aux_decl_133 R x)) (aux_sym_81 O ⊤ x) (aux_sym_81 O ⊤ y) (aux_sym_81 O ⊤ (aux_decl_133 R y))
  have h₃ := aux_sym_10973 y (aux_decl_133 R y)
  rw [dist_comm x (aux_decl_133 R x)] at h₁
  rw [dist_comm y (aux_decl_133 R y)] at h₃
  linarith [aux_sym_10973 (aux_decl_133 R x) x]

theorem dist_le_of_nnreal_lem_21 {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y]
    [AuxNs355 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (AuxNs355.dist_eq_lem_81 x y aux_sym_8482))
  have h₂ := (hf _ _).trans_eq (AuxNs355.dist_eq_lem_7 x y aux_sym_8482)
  have cn := AuxNs355.dist_le_lem_113 (f x) (f y) (f (AuxNs355.aux_sym_3431 x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, aux_sym_10020.dist_eq_of_nnreal_lem, AuxNs355.mid, NNReal.coe_ofNat]
  nlinarith

end aux_sym_4249.MeasureIntegrableNs45
