module

public import Proofs.Measure.MeasureIntegrableIntegralLe20
public import Proofs.Measure.MeasurableMeasureIntegrableEqZero
public import Proofs.Measure.MeasureIntegrableIntegralLe26

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5076
open aux_sym_10020 aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

def aux_sym_5831 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem indicator_eq_lem_7 (c : ℝ) (s : Set ℝ) : aux_sym_5831 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [aux_sym_5831, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (aux_sym_5831 c) :=
  ⟨by rw [indicator_eq_lem_7, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem aux_le_lem_4198 (c a : ℝ) :
    (aux_sym_5831 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, indicator_eq_lem_7]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def aux_sym_8482 (S : L) : aux_sym_6440 L := (aux_sym_294 S).aux_sym_366 (-(1 / 2))

theorem aux_le_lem_7576 (S : L) (a : ℝ) : (aux_sym_8482 S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [aux_sym_8482, aux_sym_3903, aux_sym_4019]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem aux_lem_6903 (S : L) : AuxNs381 (aux_sym_8482 S) (1 / 2) where
  low a ha := by rw [aux_le_lem_7576, ite_eq_left ha]
  high a ha := by rw [aux_le_lem_7576, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem aux_eq_lem_1256 (z : aux_sym_6440 L) (S : L) : aux_sym_6129 z (aux_sym_8482 S) = aux_sym_6129 z (aux_sym_294 S) - z.aux_sym_181 / 2 := by
  rw [aux_sym_8482, aux_eq_lem_12527]; ring

theorem aux_lem_6124 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    AuxNs6352 (aux_sym_8482 S) (aux_sym_8482 T) U := by
  rw [AuxNs6352, aux_eq_lem_1256, aux_eq_lem_1256, aux_eq_lem_4130, aux_eq_lem_4130, aux_eq_lem_8348, hS, hT]; ring

variable (hm : aux_sym_127 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem aux_eq_zero_lem_1758 : (aux_sym_8482 S).aux_sym_181 = 0 := by rw [aux_sym_8482, aux_eq_lem_11344, aux_eq_lem_8348, hm, hS]; ring

theorem aux_eq_lem_6637 (hT : val T = 1 / 2) : aux_sym_6129 (aux_sym_8482 S) (aux_sym_8482 T) = val (S ⊓ T) - 1 / 4 := by
  rw [aux_eq_lem_1256, aux_eq_zero_lem_1758 hm hS, aux_sym_876, aux_eq_lem_1256, aux_eq_lem_4130, aux_eq_lem_8348, hT, inf_comm]; ring

theorem aux_eq_lem_15156 : aux_sym_2804 (aux_sym_8482 S) = 1 / 2 := by
  refine (sq_eq_sq₀ (aux_sym_6881 _) (by norm_num)).1 ?_
  rw [← aux_sym_2604, aux_eq_lem_6637 hm hS hS, inf_idem, hS]; norm_num

theorem aux_lem_24527 (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : aux_sym_9799 (aux_sym_8482 S) (aux_sym_8482 T) :=
  aux_eq_zero_lem_249 (by rw [aux_eq_lem_15156 hm hS, aux_eq_lem_15156 hm hT])
    (by rw [aux_eq_lem_6637 hm hS hT, h, aux_sym_7861.val_bot, aux_eq_lem_15156 hm hS]; norm_num)

theorem aux_lem_4677 : (aux_sym_8482 S).aux_decl_3 = aux_sym_5831 (1 / 2) :=
  aux_eq_lem_9475 _ fun a => by
    rw [aux_le_lem_4198, aux_le_lem_7576]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← aux_sym_127, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, aux_sym_7861.val_bot] <;> norm_num

omit hm hS

theorem eq_of_nnreal_lem_408 {x : aux_sym_6440 L} {r : ℝ} (hx : x.aux_decl_3 = aux_sym_5831 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).aux_decl_3 = aux_sym_5831 (c * r) :=
  aux_eq_lem_9475 _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [aux_sym_10291 hc, ← aux_eq_lem_3850, hx, aux_le_lem_4198, div_le_iff₀' pos, mul_neg]

theorem AuxNs381.box {x y : aux_sym_6440 L} {R R' : ℝ} (hx : AuxNs381 x R) (hy : AuxNs381 y R') : AuxNs381 (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using aux_le_lem_6193 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (aux_le_lem_1601 (z := const (R + R')) (fun b c => ?_) a).trans (aux_eq_lem_3421 ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [aux_eq_lem_12571 (by linarith)]
    exact le_top

theorem AuxNs381.aux_decl_211 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) {x : aux_sym_6440 L} {R : ℝ} (hx : AuxNs381 x R) :
    AuxNs381 (aux_decl_211 f aux_sym_6589 ht x) R where
  low a ha := by rw [aux_sym_824, hx.low a ha, ht]
  high a ha := by rw [aux_sym_824, hx.high a ha, aux_eq_lem_5399 f aux_sym_6589]

theorem aux_eq_lem_1606 (x : aux_sym_6440 L) {a b : ℝ} (h : a ≤ b) : x.aux_decl_3.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, aux_eq_lem_3850, aux_eq_lem_3850]
end aux_sym_4249.aux_sym_1256.AuxNs5076
