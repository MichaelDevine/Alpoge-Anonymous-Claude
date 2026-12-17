module

public import Proofs.Measure.MeasureIntegralFilter12
public import Proofs.Measure.MeasureTendstoEventuallyMem2
import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440

section Shift
variable {L : Type*} [aux_sym_7861 L] (a : ℝ) (k : ℝ≥0) (y : aux_sym_6440 L)

def shift : ℤ := ⌊(mid a k y).aux_sym_181⌋

def auxDef_11272 : aux_sym_6440 L := (mid a k y).aux_sym_366 (-shift a k y : ℤ)

def auxDef_11027 : aux_sym_6440 L := (aux_sym_5108 a k y).aux_sym_366 (shift a k y)

theorem aux_eq_lem_1355 : auxDef_11027 a k y ⊞₂ auxDef_11272 a k y = y := by
  rw [auxDef_11027, auxDef_11272, aux_eq_lem_14433, aux_sym_7494 (aux_sym_5108 a k y), aux_eq_lem_14433, aux_eq_lem_752,
    aux_sym_7494, eq_of_nnreal_lem_487]
  simp

theorem aux_lem_26994 : auxDef_7304 (auxDef_11027 a k y) (auxDef_11272 a k y) :=
  (aux_lem_9453.aux_sym_366 _).aux_lem_32116 (aux_lem_16881.aux_sym_366 _)

variable (hm : aux_sym_4249.aux_sym_127 L = 1)
include hm

theorem aux_le_lem_8533 : |(auxDef_11272 a k y).aux_sym_181| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).aux_sym_181
  have h₁ := Int.lt_floor_add_one (mid a k y).aux_sym_181
  rw [auxDef_11272, aux_eq_lem_11344, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem aux_le_lem_8283 : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (AuxNs2793.aux_le_lem_169 hm
    (aux_lem_7572 (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).aux_sym_181
  have h₁ := Int.lt_floor_add_one (mid a k y).aux_sym_181
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem aux_lem_8888 : (auxDef_11272 a k y).AuxNs381 (2 * k + 1) := by
  have := aux_lem_6042 (aux_lem_7572 (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using aux_le_lem_8283 a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem dist_le_lem_111 {v : aux_sym_6440 L} {r : ℝ} (h : v.AuxNs381 r) :
    ∃ w : aux_sym_6440 L, w.AuxNs381 (r + (2 * k + 1)) ∧ dist (auxDef_11027 a k y) w ≤ dist y v := by
  refine ⟨(aux_sym_5108 a k v).aux_sym_366 (shift a k y), ?_, ?_⟩
  · have := aux_lem_6042 (aux_lem_5707 (a := a) (k := k) h) (aux_le_lem_8283 a k y hm)
    convert this using 1
    ring
  · rw [auxDef_11027, dist_eq_lem_94]
    exact dist_le_lem_243 y v

theorem dist_le_of_nnreal_lem_50 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (auxDef_11272 a k y).aux_sym_2728 (t • aux_sym_294 (y.step j)).aux_sym_2728 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : aux_sym_10020.aux_sym_2804 (aux_sym_294 (y.step j)).aux_sym_2728 ≤ 1 := (aux_le_lem_2853 hm _).trans <| by
    nlinarith [aux_eq_lem_10643 (y.step j), (AuxStruct315.aux_le_lem_5883 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ aux_sym_10020.aux_sym_2804 (aux_sym_294 (y.step j)))]
  have aux_sym_3679 := Real.abs_le_sqrt (dist_le_lem_72 (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at aux_sym_3679
  rw [auxDef_11272, aux_eq_lem_14391 hm]
  refine (dist_triangle _ ((k : ℝ≥0) • aux_sym_294 (y.step j)).aux_sym_2728 _).trans
    (add_le_add ((dist_le_lem_184 hm _ _).trans aux_sym_3679) ?_)
  rw [eq_of_nnreal_lem_268, eq_of_nnreal_lem_268, aux_sym_10020.dist_nnreal_fld]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem aux_lem_25340 (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_10033.AuxNs2652 (mid a k y) k := by
  refine aux_sym_10033.AuxNs2652.aux_lem_33218 (fun c => ?_) (by simpa using aux_lem_7572 (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [aux_le_lem_8327, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem aux_lem_33046 (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_10033.AuxNs2652 (aux_sym_5108 a k y) (ρ + k) := by
  refine aux_sym_10033.AuxNs2652.aux_lem_33218 (fun c => ?_) (by simpa using aux_lem_5707 (a := a) (k := k) h.aux_sym_7862)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [aux_le_lem_1785, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem aux_lem_26326 (hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1) (h : aux_sym_10033.AuxNs2652 y ρ) :
    aux_sym_10033.AuxNs2652 (auxDef_11272 a k y) (2 * k + 1) :=
  .aux_lem_33218 ((aux_lem_25340 a k h).aux_sym_366 _).1 (by simpa using aux_lem_8888 (a : ℝ) (k : ℝ≥0) y hm)

theorem aux_lem_25260 (hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1) (h : aux_sym_10033.AuxNs2652 y ρ) :
    aux_sym_10033.AuxNs2652 (auxDef_11027 a k y) (ρ + (2 * k + 1)) := by
  refine .aux_lem_33218 ((aux_lem_33046 a k h).aux_sym_366 _).1 ?_
  rw [auxDef_11027]
  convert aux_lem_6042 (aux_lem_5707 (a := a) (k := k) h.aux_sym_7862)
    (aux_le_lem_8283 (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end AuxNs1832

section AuxNs1028
variable {R : AuxNs6363} {S : AuxStruct10 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem aux_lem_22804 (h : S.A.AuxNs1526 y) : S.A.AuxNs1526 (auxDef_11272 a k y) :=
  (h.aux_lem_14873 aux_lem_16881).aux_sym_366 _

theorem aux_lem_32300 (h : S.A.AuxNs1526 y) : S.A.AuxNs1526 (auxDef_11027 a k y) :=
  (h.aux_lem_14873 aux_lem_9453).aux_sym_366 _

theorem aux_eq_lem_10716 (h : aux_sym_10033.AuxNs2652 y ρ) :
    S.d.D (auxDef_11027 a k y) + S.d.D (auxDef_11272 a k y) = S.d.D y := by
  have hr := aux_lem_33046 a k h
  have hw := aux_lem_25340 a k h
  obtain ⟨hb, hs⟩ := AuxStruct10.finset_sum_mem_lem_43 hr hw (aux_lem_9453.aux_lem_32116 aux_lem_16881) S.d.deg
  rw [auxDef_11027, auxDef_11272, AuxNs2793.aux_eq_lem_9841, AuxNs2793.aux_eq_lem_9841]
  unfold AuxNs273.D
  conv_rhs => rw [← eq_of_nnreal_lem_487 (a : ℝ) (k : ℝ≥0) y]
  rw [hr.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858, hw.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858,
    hb.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858, hs]
  ring

theorem aux_le_lem_9738 (fin : S.A.AuxNs1526 y) (h : aux_sym_10033.AuxNs2652 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (auxDef_11272 a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, aux_sym_9131⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [auxDef_11272, AuxNs2793.aux_eq_lem_9841, AuxNs273.D, (aux_lem_25340 a k h).integral_lem_8 _ S.d.aux_lem_32774
    S.d.aux_eq_zero_lem_858, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, aux_le_lem_8327, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum aux_sym_9131
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, aux_le_lem_8327, show x ≤ 0 by omega, S.d.aux_eq_zero_lem_858]

end AuxNs1028

end aux_sym_4249.AuxNs1028.AuxNs6111
