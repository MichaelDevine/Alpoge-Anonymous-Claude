module

public import Proofs.Measure.MeasurableMeasureIntegrableLe66
public import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private theorem aux_eq_lem_5448 (x y : aux_sym_6440 L) (c d : ℝ) :
    aux_decl_825 (x.aux_sym_366 c) (y.aux_sym_366 d) = (aux_decl_825 x y).map fun p => (p.1 + c, p.2 + d) := by
  apply eq_of_measure_lem_10; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    aux_sym_3903, aux_sym_3903, ← aux_eq_lem_1601]
  congr 1; ext p; simp [Prod.le_def]

theorem aux_eq_lem_12989 (x y : aux_sym_6440 L) (c : ℝ) :
    aux_decl_825 (x.aux_sym_366 c) y = (aux_decl_825 x y).map fun p => (p.1 + c, p.2) := by
  simpa only [aux_eq_lem_6083, add_zero] using aux_eq_lem_5448 x y c 0

private theorem measurable_lem_153 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem aux_le_lem_7046 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_decl_825 (aux_sym_294 (x.step a)) y = (aux_decl_825 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply eq_of_measure_lem_10; intro s b
  rw [map_measureReal_apply ((measurable_lem_153 a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), aux_sym_4019]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← aux_eq_lem_8665 x y b]; congr 1
  on_goal 2 => rw [← aux_eq_lem_1601]; congr 1
  on_goal 3 => rw [bot_inf_eq, aux_sym_7861.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem integral_eq_lem_109 (x y : aux_sym_6440 L) : x.aux_sym_181 = ∫ p, p.1 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_eq_lem_87 (x y : aux_sym_6440 L) : y.aux_sym_181 = ∫ p, p.2 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_6242 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_lem_87 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable (by norm_num)
theorem integrable_lem_50 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.2) (aux_decl_825 x y) :=
  (aux_lem_1879 x y).integrable (by norm_num)
theorem integrable_lem_9 (x y : aux_sym_6440 L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable_mul (aux_lem_1879 x y)

theorem aux_eq_lem_2540 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_6129 (x.aux_sym_366 c) y = aux_sym_6129 x y + c * y.aux_sym_181 := by
  rw [aux_sym_4277, aux_sym_4277, aux_eq_lem_12989, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_lem_9 x y) ((integrable_lem_50 x y).const_mul c),
    integral_const_mul, ← integral_eq_lem_87 x]

theorem aux_eq_lem_12527 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_6129 x (y.aux_sym_366 c) = aux_sym_6129 x y + c * x.aux_sym_181 := by
  rw [aux_sym_876, aux_eq_lem_2540, aux_sym_876]

theorem aux_eq_lem_13215 (c : ℝ) : (0 : aux_sym_6440 L).aux_sym_366 c = const c :=
  aux_sym_6440.ext (funext fun a => by simp only [aux_sym_3903, aux_sym_8603, aux_sym_7735, sub_nonpos])

theorem aux_eq_lem_2372 (c : ℝ) (y : aux_sym_6440 L) : aux_sym_6129 (const c) y = c * y.aux_sym_181 := by
  rw [← aux_eq_lem_13215, aux_eq_lem_2540, aux_eq_zero_lem_1076, zero_add]

theorem aux_eq_lem_11344 (x : aux_sym_6440 L) (c : ℝ) : (x.aux_sym_366 c).aux_sym_181 = x.aux_sym_181 + c * aux_sym_127 L := by
  rw [integral_eq_lem_109 _ x, aux_eq_lem_12989, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_lem_87 x x) (integrable_const c), aux_eq_lem_11026, ← integral_eq_lem_109, mul_comm]

theorem aux_mem_lem_935 {x : aux_sym_6440 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.aux_decl_3, a ∈ Icc (-R) R := by
  have hlo : x.aux_decl_3 (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, aux_eq_lem_10225, h₁]; simp [aux_sym_127]
  have aux_sym_10764 : ∀ a > R, x.aux_decl_3 (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, aux_eq_lem_3850, h₂ a ha, aux_sym_7861.val_bot]
  have hhi : x.aux_decl_3 (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => aux_sym_10764 (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem aux_sym_1080 (t : ℝ≥0) (x : aux_sym_6440 L) : (t • x).aux_sym_181 = t * x.aux_sym_181 := by
  rw [aux_eq_lem_22, integral_eq_lem_109 _ (aux_sym_226 1 x), eq_of_nnreal_lem_490, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← integral_eq_lem_109]

theorem integral_le_lem_12 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂aux_decl_825 x y := by
  rw [aux_sym_4277, aux_le_lem_7046, integral_map
    ((measurable_lem_153 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem aux_eq_lem_8024 (S : L) : (aux_sym_294 S).step 1 = S :=
  aux_eq_lem_7326 S one_pos le_rfl

theorem aux_eq_lem_483 (x y : aux_sym_6440 L) (a b : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) (aux_sym_294 (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [integral_le_lem_12, aux_eq_lem_4314 (aux_sym_294 (y.step b)) x, aux_le_lem_7046,
    integral_map measurable_swap.aemeasurable
      (by exact (measurable_lem_153 a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurable_lem_153 b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurable_lem_153 a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← aux_eq_lem_1601,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem aux_eq_lem_4130 (S T : L) : aux_sym_6129 (aux_sym_294 S) (aux_sym_294 T) = val (S ⊓ T) := by
  simpa only [aux_eq_lem_8024] using aux_eq_lem_483 (aux_sym_294 S) (aux_sym_294 T) 1 1

theorem aux_eq_lem_4087 : aux_sym_294 (⊤ : L) = const 1 :=
  aux_sym_6440.ext (funext fun a => by
    rw [aux_sym_4019, aux_sym_7735]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem aux_eq_zero_lem_892 : aux_sym_294 (⊥ : L) = 0 :=
  aux_sym_6440.ext (funext fun a => by rw [aux_sym_4019, aux_sym_8603]; split_ifs <;> rfl)

theorem aux_eq_lem_8348 (S : L) : (aux_sym_294 S).aux_sym_181 = val S := by
  rw [← one_mul (aux_sym_294 S).aux_sym_181, ← aux_eq_lem_2372, ← aux_eq_lem_4087, aux_eq_lem_4130, top_inf_eq]

theorem aux_sym_8397 : (0 : aux_sym_6440 L).aux_sym_181 = 0 := by rw [← aux_eq_zero_lem_892, aux_eq_lem_8348, aux_sym_7861.val_bot]

theorem aux_eq_lem_12277 (c : ℝ) : (const c : aux_sym_6440 L).aux_sym_181 = c * aux_sym_127 L := by
  rw [← aux_eq_lem_13215, aux_eq_lem_11344, aux_sym_8397, zero_add]

theorem aux_eq_lem_10643 (S : L) : aux_sym_2804 (aux_sym_294 S) ^ 2 = val S := by
  rw [← aux_sym_2604, aux_eq_lem_4130, inf_idem]

theorem integral_eq_lem_94 (x : aux_sym_6440 L) : aux_sym_2804 x ^ 2 = ∫ a, a ^ 2 ∂x.aux_decl_3 := by
  rw [← aux_sym_2604, aux_sym_4277, aux_eq_lem_8437, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem aux_eq_lem_5424 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (x : aux_sym_6440 L) :
    (aux_decl_211 f aux_sym_6589 ht x).aux_decl_3 = x.aux_decl_3 :=
  aux_eq_lem_9475 _ fun a => by rw [aux_eq_lem_3850, aux_sym_824, aux_sym_6589]

theorem aux_eq_lem_4859 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (x : aux_sym_6440 L) :
    (aux_decl_211 f aux_sym_6589 ht x).aux_sym_181 = x.aux_sym_181 := by
  simp only [aux_sym_181, aux_eq_lem_5424]

theorem dist_eq_lem_38 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : aux_sym_6440 L) : dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = dist x y := by
  have hl : aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y :=
    eq_of_measure_lem_10 _ _ fun a b => by rw [aux_eq_lem_1601, aux_sym_824, aux_sym_824, ← hi, aux_sym_6589]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, aux_sym_4449, aux_sym_4449, hl]

theorem dist_eq_lem_94 (x y : aux_sym_6440 L) (c : ℝ) : dist (x.aux_sym_366 c) (y.aux_sym_366 c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, aux_sym_4449, aux_sym_4449, aux_eq_lem_5448,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem aux_le_lem_8212 {x : aux_sym_6440 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    aux_sym_2804 x ^ 2 ≤ R ^ 2 * aux_sym_127 L := by
  rw [integral_eq_lem_94]
  calc ∫ a, a ^ 2 ∂x.aux_decl_3 ≤ ∫ _, R ^ 2 ∂x.aux_decl_3 :=
        integral_mono_ae (aux_lem_10232 x).integrable_sq (integrable_const _)
          ((aux_mem_lem_935 h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * aux_sym_127 L := by rw [integral_const, aux_eq_lem_8542, smul_eq_mul, mul_comm]

private theorem integrable_lem_31 (x y : aux_sym_6440 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (aux_decl_825 x y)) := by
  refine Integrable.mono' (((integrable_lem_50 x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem measure_lem_19 (x y : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => aux_sym_6129 (aux_sym_294 (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [integral_le_lem_12]
  exact (integrable_lem_31 x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem integral_eq_lem_85 {x : aux_sym_6440 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : aux_sym_6440 L) : aux_sym_6129 x y = -R * y.aux_sym_181 + ∫ a in -R..R, aux_sym_6129 (aux_sym_294 (x.step a)) y := by
  have hae : ∀ᵐ p ∂aux_decl_825 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [aux_eq_lem_11641]; exact aux_mem_lem_935 h₁ h₂)
  have aux_sym_7472 : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [integral_le_lem_12]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (integrable_lem_31 x y (-R) R), integral_congr_ae (hae.mono fun p hp => aux_sym_7472 p hp),
    integral_add (integrable_lem_9 x y) ((integrable_lem_50 x y).const_mul R),
    integral_const_mul, ← integral_eq_lem_87, aux_sym_4277]
  ring

end aux_sym_6440

end aux_sym_4249
