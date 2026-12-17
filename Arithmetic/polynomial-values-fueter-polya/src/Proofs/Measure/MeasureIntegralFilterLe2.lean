module

public import Proofs.Measure.MeasureIntegrableIntegralLe24

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include aux_sym_6589 in
private theorem aux_le_lem_1228 (S T : L) : val (S ⊓ T) ≤ val (f S ⊓ f T) :=
  (aux_sym_6589 _).ge.trans (aux_sym_5520 (f.mono.map_inf_le S T))

include aux_sym_6589 in
private theorem aux_le_lem_3651 (S : L) (y : aux_sym_6440 L) (b : ℝ) : val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  rw [aux_sym_6589 S]
  exact sub_le_sub_right (aux_le_lem_1228 f aux_sym_6589 _ _) _

private theorem aux_le_lem_5095 (S : L) (y : aux_sym_6440 L) : aux_sym_6129 (aux_sym_294 S) y ≤ aux_sym_6129 (aux_sym_294 (f S)) (aux_decl_211 f aux_sym_6589 ht y) := by
  rw [integral_le_lem_47, integral_le_lem_47]
  exact integral_mono (integrable_le_lem_2 _ _) (integrable_le_lem_2 _ _) (aux_le_lem_3651 f aux_sym_6589 S y)

private theorem aux_le_lem_8656 (x y : aux_sym_6440 L) (a : ℝ) : aux_sym_6129 (aux_sym_294 (x.step a)) y - (if a ≤ 0 then y.aux_sym_181 else 0) ≤
    aux_sym_6129 (aux_sym_294 (f (x.step a))) (aux_decl_211 f aux_sym_6589 ht y) - if a ≤ 0 then (aux_decl_211 f aux_sym_6589 ht y).aux_sym_181 else 0 := by
  rw [aux_eq_lem_4859]
  exact sub_le_sub_right (aux_le_lem_5095 f aux_sym_6589 ht _ y) _

theorem aux_le_lem_396 (x y : aux_sym_6440 L) :
    aux_sym_6129 x y ≤ aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ∧ aux_sym_2804 (aux_decl_211 f aux_sym_6589 ht x) = aux_sym_2804 x := by
  refine ⟨?_, (sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [integral_eq_lem_94, integral_eq_lem_94, aux_eq_lem_5424])⟩
  rw [integral_lem_11, integral_lem_11]
  exact integral_mono (integrable_le_lem_5 _ _) (integrable_le_lem_5 _ _) (aux_le_lem_8656 f aux_sym_6589 ht x y)

private theorem aux_eq_lem_5300 {S : L} {y : aux_sym_6440 L} (h : aux_sym_6129 (aux_sym_294 (f S)) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 (aux_sym_294 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [integral_le_lem_47, integral_le_lem_47] at h
  have ae := measure_of_integrable_integral_lem (integrable_le_lem_2 S y) (integrable_le_lem_2 (f S) (aux_decl_211 f aux_sym_6589 ht y))
    (.of_forall (aux_le_lem_3651 f aux_sym_6589 S y)) h
  refine eq_of_measure_tendsto_lem (ae.mono fun c hc => ?_) (tendsto_nhds_lem_121 S y b)
    (tendsto_nhds_lem_121 (f S) (aux_decl_211 f aux_sym_6589 ht y) b)
  simpa only [aux_sym_6589 S, sub_left_inj] using hc

theorem aux_eq_lem_3696 {x y : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 x y) :
    aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y := by
  rw [integral_lem_11, integral_lem_11] at h
  have ae := measure_of_integrable_integral_lem (integrable_le_lem_5 x y) (integrable_le_lem_5 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y))
    (.of_forall (aux_le_lem_8656 f aux_sym_6589 ht x y)) h
  refine eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [aux_eq_lem_1601]
  refine aux_eq_lem_5300 f aux_sym_6589 ht (eq_of_measure_tendsto_lem (ae.mono fun c hc => ?_) (tendsto_nhds_lem_294 x y a)
    (tendsto_nhds_lem_294 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) a)).ge b
  simpa only [aux_eq_lem_4859, sub_left_inj] using hc

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include aux_sym_6589 hi in
private theorem aux_le_lem_4623 {a b : L} (h : f a ≤ f b) : a ≤ b :=
  AuxStruct315.aux_le_lem_4638 (by rw [AuxStruct315.rel, ← aux_sym_6589, ← aux_sym_6589 (a ⊓ b), hi, inf_eq_left.2 h, sub_self])

include hi in
theorem aux_eq_lem_11077 : range (aux_decl_211 f aux_sym_6589 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩ a; exact ⟨_, rfl⟩) fun y hy => ?_
  choose s hs using hy
  have inj : Function.Injective f := fun a b e => (aux_le_lem_4623 f aux_sym_6589 hi e.le).antisymm (aux_le_lem_4623 f aux_sym_6589 hi e.ge)
  have anti : Antitone s := fun a b hab => aux_le_lem_4623 f aux_sym_6589 hi (by rw [hs, hs]; exact y.anti hab)
  have aux_sym_10973 : ∀ A B : L, B ≤ A → val (f A) - val (f B) ≤ 1 * (val A - val B) :=
    fun A B _ => by rw [aux_sym_6589, aux_sym_6589, one_mul]
  have h_step_49808 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, aux_sym_6589]
  have aux_sym_10508 : aux_sym_127 L = aux_sym_127 L' := by rw [aux_sym_127, aux_sym_127, ← aux_sym_6589, ht]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, aux_sym_6440.ext (funext hs)⟩
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', aux_sym_7861.i_inf_eq_lem_5 f.mono aux_sym_10973 dir]
    simp only [hs]
  · rw [aux_sym_7861.i_sup_eq_lem_24 f.mono aux_sym_10973 anti.directed_le, ht]
    simpa only [hs] using y.top
  · rw [aux_sym_7861.i_inf_eq_lem_5 f.mono aux_sym_10973 anti.directed_ge, aux_eq_lem_5399 f aux_sym_6589]
    simpa only [hs] using y.bot
  · simpa only [h_step_49808] using y.integrable_fld
  · simpa only [h_step_49808, aux_sym_10508] using y.integrable_fld_2
end h_step_31265

section h_step_5233
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C : ℝ)
  (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

private theorem aux_le_lem_7557 (x y : aux_sym_6440 L) {r : ℝ} (hr : 0 ≤ r) :
    aux_sym_3447 (auxDef_2180 f C aux_sym_6589 ht hb x) (auxDef_2180 f C aux_sym_6589 ht hb y) r ≤ C * aux_sym_3447 x y r := by
  rw [aux_sym_3447, aux_sym_3447, ← integral_const_mul]
  refine integral_mono (integrable_lem_19 _ _ r hr) ((integrable_lem_19 x y r hr).const_mul C) fun a => ?_
  exact (sub_le_sub_left (aux_sym_5520 (f.mono.map_inf_le _ _)) _).trans (aux_sym_6589 _ _ inf_le_left)

theorem dist_le_lem_85 (x y : aux_sym_6440 L) : dist (auxDef_2180 f C aux_sym_6589 ht hb x) (auxDef_2180 f C aux_sym_6589 ht hb y) ≤ √C * dist x y := by
  have pos : 0 ≤ 2 * ∫ r in Ioi (0 : ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r) :=
    mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg
      (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _) (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _))
  rw [integral_dist_eq_lem_3, integral_dist_eq_lem_3, ← Real.sqrt_mul' _ pos, mul_left_comm, ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  refine setIntegral_mono_on ((integrable_lem_15 _ _).add (integrable_lem_15 _ _))
    (((integrable_lem_15 x y).add (integrable_lem_15 y x)).const_mul C) measurableSet_Ioi fun r hr => ?_
  rw [mul_add]
  exact add_le_add (aux_le_lem_7557 f C aux_sym_6589 ht hb x y (le_of_lt hr)) (aux_le_lem_7557 f C aux_sym_6589 ht hb y x (le_of_lt hr))

end h_step_5233

end aux_sym_4249.aux_sym_6440.AuxNs820
