module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodLog8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.MeasurableMeasureNs107

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200 aux_sym_10207.AuxNs200.AuxNs1422

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem measurable_lem_122 (P : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (P.aux_sym_3831 h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem aux_le_lem_1352 (P : aux_sym_2427) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.aux_sym_3831 h η j μ ≤ B := by
  unfold aux_sym_2427.aux_sym_3831; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem of_nnreal_lem_353 (P : aux_sym_2427) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    aux_sym_9833.AuxNs5949 m (P.aux_sym_3831 h η) := by
  refine ⟨measurable_lem_122 P h η, ⟨B, aux_le_lem_1352 P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_2427.aux_sym_3831; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [aux_sym_2427.aux_sym_3831, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem aux_le_lem_8143 (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem aux_eq_zero_lem_1603 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem aux_le_lem_215 (i j : ℕ) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i (j + 1) k ≤ AuxNs259.auxDef_13334 r η k₀ i j k := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem aux_le_lem_299 (i j : ℕ) (k : ℤ) : aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≤ 1 := by
  unfold aux_sym_9583
  split_ifs <;> first
      | exact aux_le_lem_8143 i j k
      | exact le_refl _
      | exact zero_le

private theorem nnreal_le_lem_37 (i j : ℕ) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold aux_sym_6792
  split_ifs
  · calc (r : ℝ≥0) * AuxNs259.auxDef_13334 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (aux_le_lem_8143 i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem aux_eq_zero_lem_714 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k = 0 := by
  unfold aux_sym_9583
  split_ifs <;> first
      | rfl
      | exact aux_eq_zero_lem_1603 hr i hj k
      | (exfalso; omega)

private theorem aux_eq_zero_lem_399 (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k = 0 := by
  unfold aux_sym_6792
  split_ifs <;> first
      | rfl
      | rw [aux_eq_zero_lem_1603 hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem aux_le_lem_4055 (i j : ℕ) (k : ℤ) :
    aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (j + 1) k ≤ aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k := by
  unfold aux_sym_9583
  split_ifs <;> first
      | exact aux_le_lem_215 i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem aux_le_lem_9980 (i j : ℕ) (k : ℤ) :
    aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (j + 1) k ≤ aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k := by
  unfold aux_sym_6792
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (aux_le_lem_215 i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem aux_le_lem_8910 (i l j : ℕ) (k : ℤ) : AuxNs1422.nnrealDef_110 h η β r k₀ i l j k ≤ 1 := by
  unfold AuxNs1422.nnrealDef_110
  refine div_le_one_of_le₀ ?_ zero_le
  calc ((aux_sym_637 β r - l : ℕ) : ℝ≥0) * aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k
        + aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) j k
      ≤ ((aux_sym_637 β r - l : ℕ) : ℝ≥0) * 1 + 2 * (r : ℝ≥0) :=
        add_le_add (mul_le_mul_of_nonneg_left (aux_le_lem_299 i j k) zero_le) (nnreal_le_lem_37 i j k)
    _ = ((aux_sym_637 β r - l : ℕ) : ℝ≥0) + 2 * r := by rw [mul_one]

private theorem aux_le_lem_2927 (i l j : ℕ) (k : ℤ) :
    AuxNs1422.nnrealDef_110 h η β r k₀ i l (j + 1) k ≤ AuxNs1422.nnrealDef_110 h η β r k₀ i l j k := by
  unfold AuxNs1422.nnrealDef_110
  refine div_le_div_of_nonneg_right ?_ zero_le
  exact add_le_add (mul_le_mul_of_nonneg_left (aux_le_lem_4055 i j k) zero_le) (aux_le_lem_9980 i j k)

private theorem aux_eq_zero_lem_1800 (hr : 0 < r) (i l : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    AuxNs1422.nnrealDef_110 h η β r k₀ i l j k = 0 := by
  unfold AuxNs1422.nnrealDef_110
  rw [aux_eq_zero_lem_714 hr i hj k, aux_eq_zero_lem_399 hr i hj k, mul_zero, zero_add, zero_div]

theorem aux_lem_27327 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) {n : ℕ} (hrn : r ≤ n) (i l : ℕ) :
    aux_sym_9833.AuxNs5949 n (aux_sym_8570 h η β r k₀ i l) := by
  have hr : 0 < r := hN.fld_2639
  exact of_nnreal_lem_353 _ n 1 (aux_le_lem_8910 i l) (aux_le_lem_2927 i l)
    (fun j k hj => aux_eq_zero_lem_1800 hr i l (le_trans hrn hj) k)

theorem aux_le_lem_6324 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) (i l m : ℕ) (μ : ℝ) :
    aux_sym_8570 h η β r k₀ i l m μ ≤ 1 := by
  exact aux_le_lem_1352 _ 1 (aux_le_lem_8910 i l) m μ

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682.MeasurableMeasureNs107
