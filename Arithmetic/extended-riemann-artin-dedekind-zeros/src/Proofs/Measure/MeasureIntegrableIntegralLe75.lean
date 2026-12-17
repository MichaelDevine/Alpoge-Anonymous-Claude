module
public import Proofs.Measure.MeasureIntegrableIntegralLe42
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.MeasureIntegrableNs45
open aux_sym_10020 AuxStruct315 aux_sym_6440
variable {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L']

private theorem aux_le_lem_427 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hx : x.AuxNs381 R) (hy : y.AuxNs381 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    aux_sym_3447 x y r ≤ aux_sym_3447 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc aux_sym_3447 x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => aux_le_lem_9282 _ _)
            ((integrable_lem_19 x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, aux_sym_7315 (out a ha)]
            exact aux_le_lem_9282 _ _
      _ = aux_sym_3447 x' y' r + 2 * R * δ := by
          rw [integral_add (integrable_lem_19 x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold aux_sym_6440.aux_sym_3447
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : aux_sym_3447 x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => aux_sym_7315 (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact aux_le_lem_9860 _ _ _

private theorem integral_le_lem_33 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.AuxNs381 R)
    (hy : y.AuxNs381 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, aux_sym_3447 x y r ≤ (∫ r in Ioi 0, aux_sym_3447 x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, aux_sym_3447 x y r
      ≤ ∫ r in Ioi 0, (aux_sym_3447 x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrable_lem_15 x y) ((integrable_lem_15 x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => aux_le_lem_427 hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, aux_sym_3447 x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrable_lem_15 x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem integral_dist_eq_lem_2 {M : Type*} [aux_sym_7861 M] (x y : aux_sym_6440 M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, aux_sym_3447 x y r) + ∫ r in Ioi 0, aux_sym_3447 y x r) := by
  rw [integral_dist_eq_lem_3, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (aux_le_lem_9860 _ _ _) (aux_le_lem_9860 _ _ _))),
    integral_add (integrable_lem_15 x y) (integrable_lem_15 y x)]

theorem dist_le_lem_63 {x y : aux_sym_6440 L} {x' y' : aux_sym_6440 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.AuxNs381 R)
    (hy : y.AuxNs381 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [integral_dist_eq_lem_2, integral_dist_eq_lem_2]
  linarith [integral_le_lem_33 hR hx hy h, integral_le_lem_33 hR hy hx h']

theorem aux_le_lem_6382 (O S T : L) : rel S T ≤ rel (auxDef_3954 O ⊤ S) (auxDef_3954 O ⊤ T) + val O := by
  have e : rel (auxDef_3954 O ⊤ S) (auxDef_3954 O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [AuxStruct315.rel, aux_sym_7861.aux_eq_lem_1032, aux_sym_7861.aux_eq_lem_1032, sub_sub_sub_cancel_right]; rfl
  have k := aux_eq_lem_12754 (S ⊔ O) (T ⊔ O)
  rw [AuxStruct315.rel] at k
  rw [e, inf_top_eq, inf_top_eq, aux_eq_lem_12754 S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    AuxStruct315.aux_sym_5520 (sup_le_sup le_sup_left le_sup_left)
  linarith [AuxStruct315.aux_sym_4634 T O, aux_sym_7861.aux_sym_10201 (T ⊓ O)]

theorem dist_le_lem_53 (x y : aux_sym_6440 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (aux_sym_81 O ⊤ x) (aux_sym_81 O ⊤ y) + ε := by
  obtain ⟨n, hxn, h_step_16070⟩ : ∃ n : ℕ, dist x (x.aux_decl_133 n) < ε / 8 ∧ dist y (y.aux_decl_133 n) < ε / 8 :=
    (((tendsto_nhds_lem_263 x).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_nhds_lem_263 y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with h_step_40938
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := dist_le_lem_63 (x' := aux_sym_81 O ⊤ (x.aux_decl_133 n)) (y' := aux_sym_81 O ⊤ (y.aux_decl_133 n)) hR
    (of_nnreal_lem_371 x n) (of_nnreal_lem_371 y n) (fun a b => aux_le_lem_6382 O _ _)
    (fun a b => aux_le_lem_6382 O _ _)
  have h_step_20430 : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h_step_20430 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.aux_decl_133 n) (y.aux_decl_133 n) ≤ dist (aux_sym_81 O ⊤ (x.aux_decl_133 n)) (aux_sym_81 O ⊤ (y.aux_decl_133 n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := aux_sym_81 O ⊤ (x.aux_decl_133 n)) (y := aux_sym_81 O ⊤ (y.aux_decl_133 n))) hε.le]
  have lx : dist (aux_sym_81 O ⊤ x) (aux_sym_81 O ⊤ (x.aux_decl_133 n)) ≤ dist x (x.aux_decl_133 n) := by
    simpa using (aux_lem_28523 O ⊤).dist_le_mul x (x.aux_decl_133 n)
  have ly : dist (aux_sym_81 O ⊤ y) (aux_sym_81 O ⊤ (y.aux_decl_133 n)) ≤ dist y (y.aux_decl_133 n) := by
    simpa using (aux_lem_28523 O ⊤).dist_le_mul y (y.aux_decl_133 n)
  linarith [dist_triangle4 x (x.aux_decl_133 n) (y.aux_decl_133 n) y, dist_comm y (y.aux_decl_133 n),
    dist_triangle4 (aux_sym_81 O ⊤ (x.aux_decl_133 n)) (aux_sym_81 O ⊤ x) (aux_sym_81 O ⊤ y) (aux_sym_81 O ⊤ (y.aux_decl_133 n)),
    dist_comm (aux_sym_81 O ⊤ (x.aux_decl_133 n)) (aux_sym_81 O ⊤ x)]

theorem dist_le_of_nnreal_lem_21 {X Y : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y]
    [AuxNs355 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (AuxNs355.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, AuxNs355.mid, AuxNs355.dist_eq_lem_81 x y aux_sym_8482]; ring))
  have hy : dist (f (AuxNs355.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [AuxNs355.mid, AuxNs355.dist_eq_lem_7 x y aux_sym_8482]; ring))
  have cn := AuxNs355.dist_le_lem_113 (f x) (f y) (f (AuxNs355.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (AuxNs355.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • AuxNs355.mid (f x) (f y) from rfl, aux_sym_10020.aux_sym_9889]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end aux_sym_4249.MeasureIntegrableNs45
