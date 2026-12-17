module

public import Proofs.Measure.MeasureFilterDist11
public import Proofs.Measure.MeasureTendstoEventuallyMem
import Proofs.Measure.MeasureFilterDistLe2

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
  rw [auxDef_11027, auxDef_11272, aux_eq_lem_14433, aux_sym_7494, aux_eq_lem_14433, aux_sym_7494, eq_of_nnreal_lem_487, aux_eq_lem_752]
  simp

theorem aux_lem_26994 : auxDef_7304 (auxDef_11027 a k y) (auxDef_11272 a k y) :=
  (aux_lem_9453.aux_sym_366 _).aux_lem_32116 (aux_lem_16881.aux_sym_366 _)

variable (hm : aux_sym_4249.aux_sym_127 L = 1)
include hm

theorem aux_le_lem_8533 : |(auxDef_11272 a k y).aux_sym_181| ≤ 1 := by
  rw [auxDef_11272, aux_eq_lem_11344, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).aux_sym_181, Int.lt_floor_add_one (mid a k y).aux_sym_181]

theorem aux_le_lem_8283 : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (AuxNs2793.aux_le_lem_169 hm (aux_lem_7572 (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).aux_sym_181, Int.lt_floor_add_one (mid a k y).aux_sym_181]

theorem aux_lem_8888 : (auxDef_11272 a k y).AuxNs381 (2 * k + 1) :=
  (aux_lem_6042 aux_lem_7572 (by simpa only [Int.cast_neg, abs_neg] using aux_le_lem_8283 a k y hm)).mono
    (by linarith)

theorem dist_le_lem_111 {v : aux_sym_6440 L} {r : ℝ} (h : v.AuxNs381 r) :
    ∃ w : aux_sym_6440 L, w.AuxNs381 (r + (2 * k + 1)) ∧ dist (auxDef_11027 a k y) w ≤ dist y v :=
  ⟨(aux_sym_5108 a k v).aux_sym_366 (shift a k y), (aux_lem_6042 (aux_lem_5707 h) (aux_le_lem_8283 a k y hm)).mono (by linarith),
    (dist_eq_lem_94 _ _ _).trans_le (dist_le_lem_243 y v)⟩

theorem dist_le_of_nnreal_lem_50 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (auxDef_11272 a k y).aux_sym_2728 (t • aux_sym_294 (y.step j)).aux_sym_2728 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have aux_sym_6851 : dist (mid a k y) (k • aux_sym_294 (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (dist_le_lem_72 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : aux_sym_10020.aux_sym_2804 (aux_sym_294 (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (aux_sym_6881 _)).1 ((aux_eq_lem_10643 _).trans_le ((aux_sym_630 _).trans_eq hm))
  have aux_sym_7026 : dist (k • aux_sym_294 (y.step j)) (t • aux_sym_294 (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_nnreal_fld k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [auxDef_11272, aux_eq_lem_14391 hm]
  exact (dist_le_lem_184 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add aux_sym_6851 aux_sym_7026))
end Shift

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem aux_iff_lem_469 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem aux_lem_25340 (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_10033.AuxNs2652 (mid a k y) k := by
  refine .aux_lem_33218 (fun c => ?_) aux_lem_7572
  have low := aux_iff_lem_469 c 0
  have high := aux_iff_lem_469 c k
  push_cast at low high
  simp only [aux_le_lem_8327, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem aux_lem_33046 (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_10033.AuxNs2652 (aux_sym_5108 a k y) (ρ + k) := by
  refine .aux_lem_33218 (fun c => ?_) ((aux_lem_5707 h.aux_sym_7862).mono (by simp))
  simp only [aux_le_lem_1785, NNReal.coe_natCast, aux_iff_lem_469, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem aux_le_lem_4990 (hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := aux_le_lem_8283 a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem aux_lem_26326 (hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1) (h : aux_sym_10033.AuxNs2652 y ρ) : aux_sym_10033.AuxNs2652 (auxDef_11272 a k y) (2 * k + 1) :=
  ((aux_lem_25340 a k h).aux_sym_366 _).aux_sym_224 (by have := aux_le_lem_4990 a k hm y; omega)

theorem aux_lem_25260 (hm : aux_sym_4249.aux_sym_127 (M.Sub Unit) = 1) (h : aux_sym_10033.AuxNs2652 y ρ) :
    aux_sym_10033.AuxNs2652 (auxDef_11027 a k y) (ρ + (2 * k + 1)) :=
  ((aux_lem_33046 a k h).aux_sym_366 _).aux_sym_224 (by have := aux_le_lem_4990 a k hm y; omega)
end AuxNs1832

section AuxNs1028
variable {R : AuxNs6363} {S : AuxStruct10 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem aux_lem_22804 (h : S.A.AuxNs1526 y) : S.A.AuxNs1526 (auxDef_11272 a k y) := h.aux_lem_14873 (aux_lem_16881.aux_sym_366 _)

theorem aux_lem_32300 (h : S.A.AuxNs1526 y) : S.A.AuxNs1526 (auxDef_11027 a k y) := h.aux_lem_14873 (aux_lem_9453.aux_sym_366 _)

theorem aux_eq_lem_10716 (h : aux_sym_10033.AuxNs2652 y ρ) : S.d.D (auxDef_11027 a k y) + S.d.D (auxDef_11272 a k y) = S.d.D y := by
  have h_step_724 := aux_lem_25260 a k (AuxNs2793.aux_sym_1852 S.A) h
  have h_step_3708 := aux_lem_26326 a k (AuxNs2793.aux_sym_1852 S.A) h
  obtain ⟨aux_sym_5829, sum⟩ := AuxStruct10.finset_sum_mem_lem_43 h_step_724 h_step_3708 (aux_lem_26994 _ _ y) S.d.deg
  rw [← aux_sym_5829.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858, ← h_step_724.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858,
    ← h_step_3708.integral_lem_8 _ S.d.aux_lem_32774 S.d.aux_eq_zero_lem_858, aux_eq_lem_1355] at sum
  simp only [AuxNs273.D, sum, neg_add]

theorem aux_le_lem_9738 (fin : S.A.AuxNs1526 y) (h : aux_sym_10033.AuxNs2652 y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (auxDef_11272 a k y) := by
  obtain ⟨j, hj, aux_sym_9131⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • aux_sym_294 (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.aux_eq_lem_1792, ← NNReal.coe_natCast, ← S.d.aux_sym_2338 _ 0, aux_eq_lem_6083]
  rw [← flat, auxDef_11272, AuxNs2793.aux_eq_lem_9841]
  refine neg_le_neg (integral_mono (S.d.integrable_lem_83 (fin.aux_lem_14873 aux_lem_16881))
    (S.d.integrable_lem_83 ((aux_sym_279.AuxNs1526.aux_sym_294 (fin.2 _)).smul _)) fun c => ?_)
  simp only [aux_le_lem_8327, aux_le_lem_7768, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine aux_sym_9131 _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end AuxNs1028

end aux_sym_4249.AuxNs1028.AuxNs6111
