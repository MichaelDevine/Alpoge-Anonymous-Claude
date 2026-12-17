module

public import Proofs.Measure.MeasurableMeasureIntegrableLe14
public import Proofs.Measure.MeasureIntegralTendstoEq3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

namespace aux_sym_6440
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

theorem aux_eq_lem_12989 (x y : aux_sym_6440 L) (c : ℝ) :
    aux_decl_825 (x.aux_sym_366 c) y = (aux_decl_825 x y).map fun p => (p.1 + c, p.2) :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), aux_sym_3903, ← aux_eq_lem_1601]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_lem_153 (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem aux_le_lem_7046 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_decl_825 (aux_sym_294 (x.step a)) y = (aux_decl_825 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  eq_of_measure_lem_10 _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_lem_153 a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [aux_eq_lem_13615 _ h₀, top_inf_eq, ← aux_eq_lem_8665 x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [aux_eq_lem_7326 _ h₀ h₁, ← aux_eq_lem_1601]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [aux_eq_lem_12890 _ h₁, bot_inf_eq, aux_sym_7861.val_bot, ← measureReal_empty (μ := aux_decl_825 x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem integral_eq_lem_109 (x y : aux_sym_6440 L) : x.aux_sym_181 = ∫ p, p.1 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_eq_lem_87 (x y : aux_sym_6440 L) : y.aux_sym_181 = ∫ p, p.2 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_6242 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_lem_87 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable one_le_two
theorem integrable_lem_50 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.2) (aux_decl_825 x y) :=
  (aux_lem_1879 x y).integrable one_le_two
theorem integrable_lem_9 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable_mul (aux_lem_1879 x y)

theorem aux_eq_lem_2540 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_6129 (x.aux_sym_366 c) y = aux_sym_6129 x y + c * y.aux_sym_181 := by
  rw [aux_sym_4277, aux_sym_4277, aux_eq_lem_12989, integral_map (by fun_prop) (by fun_prop), integral_eq_lem_87 x y, ← integral_const_mul,
    ← integral_add (integrable_lem_9 x y) ((integrable_lem_50 x y).const_mul c)]
  simp only [add_mul]

theorem aux_eq_lem_12527 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_6129 x (y.aux_sym_366 c) = aux_sym_6129 x y + c * x.aux_sym_181 := by
  rw [aux_sym_876, aux_eq_lem_2540, aux_sym_876]

theorem aux_eq_lem_13215 (c : ℝ) : (0 : aux_sym_6440 L).aux_sym_366 c = const c := by
  ext a; simp [aux_sym_8603, aux_sym_7735]

theorem aux_eq_lem_2372 (c : ℝ) (y : aux_sym_6440 L) : aux_sym_6129 (const c) y = c * y.aux_sym_181 := by
  rw [← aux_eq_lem_13215, aux_eq_lem_2540, aux_eq_zero_lem_1076, zero_add]

theorem aux_eq_lem_11344 (x : aux_sym_6440 L) (c : ℝ) : (x.aux_sym_366 c).aux_sym_181 = x.aux_sym_181 + c * aux_sym_127 L := by
  rw [integral_eq_lem_109 _ x, aux_eq_lem_12989, integral_map (by fun_prop) (by fun_prop), integral_eq_lem_109 x x,
    integral_add (integrable_lem_87 x x) (integrable_const c), integral_const, aux_eq_lem_11026, smul_eq_mul, mul_comm]

theorem aux_sym_8397 : (0 : aux_sym_6440 L).aux_sym_181 = 0 := by
  simpa [aux_eq_zero_lem_235] using (aux_eq_lem_2372 (L := L) 1 0).symm

theorem aux_eq_lem_12277 (c : ℝ) : (const c : aux_sym_6440 L).aux_sym_181 = c * aux_sym_127 L := by
  rw [← aux_eq_lem_13215, aux_eq_lem_11344, aux_sym_8397, zero_add]

theorem aux_sym_1080 (t : ℝ≥0) (x : aux_sym_6440 L) : (t • x).aux_sym_181 = t * x.aux_sym_181 := by
  simpa [aux_eq_lem_2372] using eq_of_nnreal_lem_359 t (const 1) x

theorem integral_le_lem_12 (x y : aux_sym_6440 L) (a : ℝ) : aux_sym_6129 (aux_sym_294 (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂aux_decl_825 x y := by
  rw [aux_sym_4277, aux_le_lem_7046, integral_map
    ((measurable_lem_153 a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem aux_eq_lem_8024 (S : L) : (aux_sym_294 S).step 1 = S := aux_eq_lem_7326 S one_pos le_rfl

theorem aux_eq_lem_483 (x y : aux_sym_6440 L) (a b : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) (aux_sym_294 (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_lem_153 a measurable_const measurable_const)
  have law : aux_decl_825 y (aux_sym_294 (x.step a)) = (aux_decl_825 x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [aux_eq_lem_4314, aux_le_lem_7046, Measure.map_map measurable_swap
      ((measurable_lem_153 a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [aux_sym_876, integral_le_lem_12, law, integral_map hm.aemeasurable
    (measurable_lem_153 b measurable_snd measurable_const).aestronglyMeasurable, ← aux_eq_lem_1601,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem aux_eq_lem_4130 (S T : L) : aux_sym_6129 (aux_sym_294 S) (aux_sym_294 T) = val (S ⊓ T) := by
  simpa only [aux_eq_lem_8024] using aux_eq_lem_483 (aux_sym_294 S) (aux_sym_294 T) 1 1

theorem aux_eq_lem_4087 : aux_sym_294 (⊤ : L) = const 1 := by
  ext a; simp only [aux_sym_4019, aux_sym_7735]; split_ifs with h h' <;> first | rfl | linarith

theorem aux_eq_zero_lem_892 : aux_sym_294 (⊥ : L) = 0 := by
  ext a; simp only [aux_sym_4019, aux_sym_8603, ite_self]

theorem aux_eq_lem_8348 (S : L) : (aux_sym_294 S).aux_sym_181 = val S := by
  simpa [aux_eq_lem_4087, aux_eq_lem_2372] using aux_eq_lem_4130 ⊤ S

theorem aux_eq_lem_10643 (S : L) : aux_sym_2804 (aux_sym_294 S) ^ 2 = val S := by rw [← aux_sym_2604, aux_eq_lem_4130, inf_idem]

theorem integral_eq_lem_94 (x : aux_sym_6440 L) : aux_sym_2804 x ^ 2 = ∫ a, a ^ 2 ∂x.aux_decl_3 := by
  have diag : aux_decl_825 x x = x.aux_decl_3.map fun a => (a, a) := eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← aux_eq_lem_3850]
    congr 1
    ext p
    simp
  rw [← aux_sym_2604, aux_sym_4277, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem aux_eq_lem_5424 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (x : aux_sym_6440 L) : (aux_decl_211 f aux_sym_6589 ht x).aux_decl_3 = x.aux_decl_3 :=
  aux_eq_lem_9475 _ fun a => by rw [aux_eq_lem_3850, aux_sym_824, aux_sym_6589]

theorem aux_eq_lem_4859 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (x : aux_sym_6440 L) :
    (aux_decl_211 f aux_sym_6589 ht x).aux_sym_181 = x.aux_sym_181 := by rw [aux_sym_181, aux_eq_lem_5424, aux_sym_181]

theorem dist_eq_lem_38 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : aux_sym_6440 L) : dist (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = dist x y := by
  simp only [integral_dist_eq_lem_3, aux_sym_3447, AuxStruct315.rel, aux_sym_824, ← hi, aux_sym_6589]

theorem dist_eq_lem_94 (x y : aux_sym_6440 L) (c : ℝ) : dist (x.aux_sym_366 c) (y.aux_sym_366 c) = dist x y := by
  have shift : ∀ (x y : aux_sym_6440 L) r, aux_sym_3447 (x.aux_sym_366 c) (y.aux_sym_366 c) r = aux_sym_3447 x y r := fun x y r => by
    rw [aux_sym_3447, aux_sym_3447, ← integral_sub_right_eq_self (fun a => AuxStruct315.rel (x.step a) (y.step (a - r))) c]
    simp only [aux_sym_3903, sub_right_comm]
  simp only [integral_dist_eq_lem_3, shift]

theorem aux_mem_lem_935 {x : aux_sym_6440 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.aux_decl_3, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.aux_decl_3, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [aux_eq_lem_10225, h₁, aux_sym_127, sub_self]
  have high : ∀ᵐ a ∂x.aux_decl_3, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.aux_decl_3 (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [aux_eq_lem_3850, h₂ _ hq, aux_sym_7861.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem aux_le_lem_8212 {x : aux_sym_6440 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    aux_sym_2804 x ^ 2 ≤ R ^ 2 * aux_sym_127 L := by
  rw [integral_eq_lem_94, ← aux_eq_lem_8542 x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (aux_lem_10232 x).integrable_sq (integrable_const _) ?_
  filter_upwards [aux_mem_lem_935 h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_lem_31 (x y : aux_sym_6440 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (aux_decl_825 x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (aux_decl_825 x y)) :=
    (integrable_lem_50 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem measure_lem_19 (x y : aux_sym_6440 L) (a b : ℝ) :
    IntervalIntegrable (fun c => aux_sym_6129 (aux_sym_294 (x.step c)) y) volume a b := by
  simp only [integral_le_lem_12]
  exact ⟨(integrable_lem_31 x y a b).integral_prod_left, (integrable_lem_31 x y b a).integral_prod_left⟩

theorem integral_eq_lem_85 {x : aux_sym_6440 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : aux_sym_6440 L) : aux_sym_6129 x y = -R * y.aux_sym_181 + ∫ a in -R..R, aux_sym_6129 (aux_sym_294 (x.step a)) y := by
  have range : ∀ᵐ p ∂aux_decl_825 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [aux_eq_lem_11641]; exact aux_mem_lem_935 h₁ h₂)
  have inner : ∀ᵐ p ∂aux_decl_825 x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [integral_le_lem_12]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_lem_31 x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_lem_9 x y) ((integrable_lem_50 x y).const_mul R),
    integral_const_mul, ← integral_eq_lem_87, ← aux_sym_4277]
  ring

end aux_sym_6440

end aux_sym_4249
