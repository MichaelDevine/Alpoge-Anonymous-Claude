module

public import Proofs.Measure.MeasurableMeasureIntegrableLe65

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

private theorem aux_sym_815 {M : Type*} [Lattice M] [AuxStruct315 M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  AuxStruct315.strict.monotone h

section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include aux_sym_6589 in
private theorem aux_le_lem_3651 (S : L) (y : aux_sym_6440 L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := aux_sym_815 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [aux_sym_6589 S, aux_sym_6589 (S ⊓ y.step b)]

private theorem aux_eq_lem_4859 (y : aux_sym_6440 L) : (aux_decl_211 f aux_sym_6589 ht y).aux_sym_181 = y.aux_sym_181 := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, aux_sym_6589]
  rw [← aux_eq_lem_4633, ← aux_eq_lem_4633, integral_le_lem_47, integral_le_lem_47]
  simp only [aux_sym_824, top_inf_eq, aux_sym_6589, htop]

private theorem aux_le_lem_8656 (x y : aux_sym_6440 L) (a : ℝ) :
    aux_sym_6129 (aux_sym_294 (x.step a)) y - (if a ≤ 0 then y.aux_sym_181 else 0) ≤
    aux_sym_6129 (aux_sym_294 (f (x.step a))) (aux_decl_211 f aux_sym_6589 ht y) - if a ≤ 0 then (aux_decl_211 f aux_sym_6589 ht y).aux_sym_181 else 0 := by
  have : aux_sym_6129 (aux_sym_294 (x.step a)) y ≤ aux_sym_6129 (aux_sym_294 (f (x.step a))) (aux_decl_211 f aux_sym_6589 ht y) := by
    rw [integral_le_lem_47, integral_le_lem_47]
    refine integral_mono (integrable_le_lem_2 _ _) (integrable_le_lem_2 _ _) fun b => ?_
    exact aux_le_lem_3651 f aux_sym_6589 _ y b
  rw [aux_eq_lem_4859]
  split_ifs <;> linarith

include aux_sym_6589 in
private theorem aux_eq_lem_15757 (x : aux_sym_6440 L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), aux_sym_6589]

theorem aux_le_lem_396 (x y : aux_sym_6440 L) :
    aux_sym_6129 x y ≤ aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ∧ aux_sym_2804 (aux_decl_211 f aux_sym_6589 ht x) = aux_sym_2804 x := by
  refine ⟨?_, ?_⟩
  · rw [integral_lem_11 x y, integral_lem_11 (aux_decl_211 f aux_sym_6589 ht x)]
    refine integral_mono (integrable_le_lem_5 _ _) (integrable_le_lem_5 _ _) fun a => ?_
    exact aux_le_lem_8656 f aux_sym_6589 ht x y a
  · have aux_sym_6294 : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht x) = aux_sym_6129 x x := by
      rw [integral_lem_11, integral_lem_11 x x]
      simp only [integral_le_lem_47, aux_sym_824, aux_eq_lem_4859, aux_eq_lem_15757 f aux_sym_6589 x, aux_sym_6589]
    simpa [aux_sym_2604, aux_sym_6881] using aux_sym_6294

private theorem aux_eq_lem_5300 {S : L} {y : aux_sym_6440 L}
    (h : aux_sym_6129 (aux_sym_294 (f S)) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 (aux_sym_294 S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [integral_le_lem_47, integral_le_lem_47] at h
  have hae := measure_of_integrable_integral_lem (integrable_le_lem_2 S y)
    (integrable_le_lem_2 (f S) (aux_decl_211 f aux_sym_6589 ht y))
    (Eventually.of_forall fun b => aux_le_lem_3651 f aux_sym_6589 S y b) h
  have h_step_2620 : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (aux_decl_211 f aux_sym_6589 ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [aux_sym_6589] at hc
    split_ifs at hc <;> linarith
  exact eq_of_measure_tendsto_lem h_step_2620 (tendsto_nhds_lem_121 S y b)
    (tendsto_nhds_lem_121 (f S) (aux_decl_211 f aux_sym_6589 ht y) b)

theorem aux_eq_lem_3696 {x y : aux_sym_6440 L} (h : aux_sym_6129 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) ≤ aux_sym_6129 x y) :
    aux_decl_825 (aux_decl_211 f aux_sym_6589 ht x) (aux_decl_211 f aux_sym_6589 ht y) = aux_decl_825 x y := by
  rw [integral_lem_11 x y, integral_lem_11 (aux_decl_211 f aux_sym_6589 ht x)] at h
  have hae := measure_of_integrable_integral_lem (integrable_le_lem_5 x y) (integrable_le_lem_5 _ _)
    (Eventually.of_forall fun a => by simpa only [aux_sym_824] using aux_le_lem_8656 f aux_sym_6589 ht x y a) h
  have h_step_2620 : (fun a => aux_sym_6129 (aux_sym_294 (x.step a)) y) =ᵐ[volume]
      fun a => aux_sym_6129 (aux_sym_294 ((aux_decl_211 f aux_sym_6589 ht x).step a)) (aux_decl_211 f aux_sym_6589 ht y) := by
    filter_upwards [hae] with a ha
    rw [aux_eq_lem_4859] at ha
    split_ifs at ha <;> linarith
  refine (eq_of_measure_lem_10 x y fun a b => ?_).symm
  rw [aux_eq_lem_1601]
  exact (aux_eq_lem_5300 f aux_sym_6589 ht (eq_of_measure_tendsto_lem h_step_2620 (tendsto_nhds_lem_294 x y a)
    (tendsto_nhds_lem_294 _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem aux_eq_lem_11077 : range (aux_decl_211 f aux_sym_6589 ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, aux_sym_824]⟩, fun hy => ?_⟩
  choose g hg using hy
  have aux_sym_1515 : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, aux_sym_6589]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| AuxStruct315.aux_eq_lem_1841 inf_le_left
    (by rw [aux_sym_1515, ← aux_sym_6589 (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have h_step_42243 : aux_sym_127 L = aux_sym_127 L' := by rw [aux_sym_127, aux_sym_127, ← ht, aux_sym_6589]
  refine ⟨aux_sym_6440.aux_decl_157 g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, aux_sym_6440.ext (funext hg)⟩
  · refine AuxStruct315.aux_eq_lem_1841 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [aux_sym_1515]
    exact ge_of_tendsto (tendsto_nhds_lem_297 y a)
      (eventually_nhdsWithin_of_forall fun b hb => aux_sym_1515 b ▸ aux_sym_815 (iInf₂_le b hb))
  · refine aux_sym_7861.aux_eq_lem_10454 (h_step_42243 ▸ le_of_tendsto (tendsto_nhds_lem_126 y) (.of_forall fun n => ?_))
    exact aux_sym_1515 (-n) ▸ aux_sym_815 (le_iSup g _)
  · have hlim := aux_sym_7861.tendsto_nhds_lem_204 y.anti
    rw [y.bot, aux_sym_7861.val_bot] at hlim
    exact aux_sym_7861.aux_eq_lem_16269 <|
      ge_of_tendsto hlim (.of_forall fun c => aux_sym_1515 c ▸ aux_sym_815 (iInf_le g c))
  · simpa only [aux_sym_1515] using y.integrable_fld
  · simpa only [aux_sym_1515, h_step_42243] using y.integrable_fld_2
end h_step_31265

section h_step_5233
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C : ℝ)
  (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include aux_sym_6589 in
private theorem aux_le_lem_1306 (S T : L) : AuxStruct315.rel (f S) (f T) ≤ C * AuxStruct315.rel S T := by
  unfold AuxStruct315.rel
  linarith [aux_sym_815 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    aux_sym_6589 S (S ⊓ T) inf_le_left]

private theorem aux_le_lem_7557 (x y : aux_sym_6440 L) {r : ℝ} (hr : 0 ≤ r) :
    aux_sym_3447 (auxDef_2180 f C aux_sym_6589 ht hb x) (auxDef_2180 f C aux_sym_6589 ht hb y) r ≤ C * aux_sym_3447 x y r := by
  unfold aux_sym_3447
  rw [← integral_const_mul]
  exact integral_mono (aux_sym_6440.integrable_lem_19 _ _ r hr) ((aux_sym_6440.integrable_lem_19 x y r hr).const_mul C)
    fun a => aux_le_lem_1306 f C aux_sym_6589 (x.step a) (y.step (a - r))

theorem dist_le_lem_85 (x y : aux_sym_6440 L) :
    dist (auxDef_2180 f C aux_sym_6589 ht hb x) (auxDef_2180 f C aux_sym_6589 ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (aux_sym_3447 x y r + aux_sym_3447 y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _)
        (integral_nonneg fun _ => AuxStruct315.aux_le_lem_9282 _ _)
  rw [integral_dist_eq_lem_3, integral_dist_eq_lem_3, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrable_lem_15 _ _).add (integrable_lem_15 _ _))
    (((integrable_lem_15 x y).add (integrable_lem_15 y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [aux_le_lem_7557 f C aux_sym_6589 ht hb x y hr.le, aux_le_lem_7557 f C aux_sym_6589 ht hb y x hr.le]

end h_step_5233

end aux_sym_4249.aux_sym_6440.AuxNs820
