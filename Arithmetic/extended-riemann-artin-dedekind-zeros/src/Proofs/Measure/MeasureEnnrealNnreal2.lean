module
public import Proofs.Measure.MeasurableMeasureIntegrableLe61
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero8
public import Proofs.Measure.MeasureTendstoNhdsLe7

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

def aux_sym_5831 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem indicator_eq_lem_7 (c : ℝ) (s : Set ℝ) : aux_sym_5831 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [aux_sym_5831, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (aux_sym_5831 c) :=
  ⟨by simp only [indicator_eq_lem_7, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem aux_le_lem_4198 (c a : ℝ) :
    (aux_sym_5831 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, indicator_eq_lem_7, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def aux_sym_8482 (S : L) : aux_sym_6440 L := (aux_sym_294 S).aux_sym_366 (-(1 / 2))

theorem aux_le_lem_7576 (S : L) (a : ℝ) : (aux_sym_8482 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [aux_sym_8482, aux_sym_3903, aux_sym_4019]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem aux_lem_6903 (S : L) : AuxNs381 (aux_sym_8482 S) (1 / 2) :=
  ⟨fun a ha => by rw [aux_le_lem_7576, ite_eq_left ha],
    fun a ha => by rw [aux_le_lem_7576, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem aux_eq_lem_1256 (z : aux_sym_6440 L) (S : L) : aux_sym_6129 z (aux_sym_8482 S) = aux_sym_6129 z (aux_sym_294 S) - z.aux_sym_181 / 2 := by
  rw [aux_sym_8482, aux_eq_lem_12527]; ring

theorem aux_lem_6124 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    AuxNs6352 (aux_sym_8482 S) (aux_sym_8482 T) U := by
  show aux_sym_6129 (aux_sym_294 U) (aux_sym_8482 S) + aux_sym_6129 (aux_sym_294 U) (aux_sym_8482 T) = 0
  rw [aux_eq_lem_1256, aux_eq_lem_1256, aux_eq_lem_4130, aux_eq_lem_4130, aux_eq_lem_8348, hS, hT]; ring

variable (hm : aux_sym_127 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem aux_eq_zero_lem_1758 : (aux_sym_8482 S).aux_sym_181 = 0 := by
  rw [aux_sym_8482, aux_eq_lem_11344, aux_eq_lem_8348, hS, hm]; norm_num

theorem aux_eq_lem_6637 (hT : val T = 1 / 2) : aux_sym_6129 (aux_sym_8482 S) (aux_sym_8482 T) = val (S ⊓ T) - 1 / 4 := by
  rw [aux_eq_lem_1256, aux_eq_zero_lem_1758 hm hS, aux_sym_8482, aux_eq_lem_2540, aux_eq_lem_4130, aux_eq_lem_8348, hT]; ring

theorem aux_eq_lem_15156 : aux_sym_2804 (aux_sym_8482 S) = 1 / 2 := by
  have h := aux_eq_lem_6637 hm hS hS
  have h0 : 0 ≤ aux_sym_2804 (aux_sym_8482 S) := dist_nonneg
  rw [aux_sym_2604, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem aux_lem_24527 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : aux_sym_9799 (aux_sym_8482 S) (aux_sym_8482 T) := by
  show aux_sym_8482 S ⊞₂ aux_sym_8482 T = 0
  refine aux_eq_zero_lem_249 (by rw [aux_eq_lem_15156 hm hT, aux_eq_lem_15156 hm hS]) ?_
  rw [aux_eq_lem_6637 hm hS hT, h, aux_sym_7861.val_bot, aux_eq_lem_15156 hm hS]; norm_num

theorem aux_lem_4677 : (aux_sym_8482 S).aux_decl_3 = aux_sym_5831 (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, aux_eq_lem_3850, aux_le_lem_4198, aux_le_lem_7576]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, aux_sym_7861.val_bot]

omit hm hS

theorem eq_of_nnreal_lem_408 {x : aux_sym_6440 L} {r : ℝ} (hx : x.aux_decl_3 = aux_sym_5831 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).aux_decl_3 = aux_sym_5831 (c * r) := by
  rw [eq_of_nnreal_lem_522, hx, aux_sym_5831, aux_sym_5831, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem AuxNs381.box {x y : aux_sym_6440 L} {R R' : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R') : AuxNs381 (x ⊞₂ y) (R + R') := by
  rw [aux_iff_lem_219] at hx hy ⊢
  have key (s t : ℝ) : (const s : aux_sym_6440 L) ⊞₂ const t = const (s + t) := by
    rw [aux_eq_lem_10516]; ext a; simp only [aux_sym_3903, aux_sym_7735, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := aux_lem_19508 hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := aux_lem_19508 hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem AuxNs381.aux_decl_211 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) {x : aux_sym_6440 L} {R : ℝ} (hx : AuxNs381 x R) :
    AuxNs381 (aux_decl_211 f aux_sym_6589 ht x) R :=
  ⟨fun a ha => by rw [aux_sym_824, hx.low a ha, ht],
    fun a ha => by rw [aux_sym_824, hx.high a ha, aux_eq_lem_5399 f aux_sym_6589]⟩

theorem aux_eq_lem_1606 (x : aux_sym_6440 L) {a b : ℝ} (h : a ≤ b) : x.aux_decl_3.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, aux_eq_lem_3850, aux_eq_lem_3850]
end aux_sym_4249.aux_sym_1256.AuxNs5076
