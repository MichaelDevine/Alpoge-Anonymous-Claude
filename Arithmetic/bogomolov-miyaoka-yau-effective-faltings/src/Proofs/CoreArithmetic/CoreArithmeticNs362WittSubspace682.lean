import Mathlib

noncomputable section

open PowerSeries Finset

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs362

variable {R : Type} [CommRing R] (ν : RingSeminorm R) {r : ℝ}

def wittSubspaceDef_682 (r : ℝ) (N : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (N + 1), ν (coeff k q) * r ^ k

private theorem abs_sum_le_lem_208 {ι : Type} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

theorem coeff_le_lem_102 (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) : 0 ≤ wittSubspaceDef_682 ν r N q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem coeff_le_lem_6 (hr : 0 ≤ r) {N k : ℕ} (hk : k ≤ N) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ wittSubspaceDef_682 ν r N q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem core_arithmetic_le_lem_3412 (hr : 0 ≤ r) {N N' : ℕ} (h : N ≤ N') (q : PowerSeries R) :
    wittSubspaceDef_682 ν r N q ≤ wittSubspaceDef_682 ν r N' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem core_arithmetic_le_lem_6774 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (p + q) ≤ wittSubspaceDef_682 ν r N p + wittSubspaceDef_682 ν r N q := by
  unfold wittSubspaceDef_682
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem core_arithmetic_le_lem_678 (N : ℕ) (q : PowerSeries R) : wittSubspaceDef_682 ν r N (-q) = wittSubspaceDef_682 ν r N q := by
  unfold wittSubspaceDef_682
  simp only [map_neg, map_neg_eq_map]

theorem core_arithmetic_le_lem_352 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (p - q) ≤ wittSubspaceDef_682 ν r N p + wittSubspaceDef_682 ν r N q := by
  rw [sub_eq_add_neg, ← core_arithmetic_le_lem_678 ν (q := q)]
  exact core_arithmetic_le_lem_6774 ν hr N p (-q)

theorem core_arithmetic_le_lem_4994 (hr : 0 ≤ r) (N : ℕ) (c : R) (q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (C c * q) ≤ ν c * wittSubspaceDef_682 ν r N q := by
  unfold wittSubspaceDef_682
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem sum_le_lem_168 (hr : 0 ≤ r) (N : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    wittSubspaceDef_682 ν r N (∑ i ∈ s, p i) ≤ ∑ i ∈ s, wittSubspaceDef_682 ν r N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wittSubspaceDef_682]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (core_arithmetic_le_lem_6774 ν hr N _ _).trans (add_le_add le_rfl ih)

theorem coeff_le_lem_124 (hν : ν 1 ≤ 1) (N : ℕ) : wittSubspaceDef_682 ν r N 1 ≤ 1 := by
  unfold wittSubspaceDef_682
  rw [sum_range_succ']
  simp only [coeff_one, pow_zero, mul_one, ite_true]
  rw [sum_eq_zero fun k _ => by simp]
  simpa using hν

theorem core_arithmetic_eq_lem_24262 (N : ℕ) (q : PowerSeries R) :
    wittSubspaceDef_682 ν r (N + 1) (X * q) = r * wittSubspaceDef_682 ν r N q := by
  unfold wittSubspaceDef_682
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem coeff_eq_zero_lem_220 (q : PowerSeries R) : wittSubspaceDef_682 ν r 0 (X * q) = 0 := by
  simp [wittSubspaceDef_682, coeff_zero_X_mul]

theorem core_arithmetic_le_lem_1032 (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (X * q) ≤ r * wittSubspaceDef_682 ν r N q := by
  cases N with
  | zero => rw [coeff_eq_zero_lem_220]; exact mul_nonneg hr (coeff_le_lem_102 ν hr _ _)
  | succ N =>
    rw [core_arithmetic_eq_lem_24262]
    exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3412 ν hr (by omega) q) hr

theorem core_arithmetic_le_lem_3788 (hr : 0 ≤ r) (N j : ℕ) (q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (X ^ j * q) ≤ r ^ j * wittSubspaceDef_682 ν r N q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (core_arithmetic_le_lem_1032 ν hr N _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem core_arithmetic_le_lem_4132 (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries R) :
    wittSubspaceDef_682 ν r (N + 1) (X ^ j * q) ≤ r ^ j * wittSubspaceDef_682 ν r N q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, core_arithmetic_eq_lem_24262, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_3788 ν hr N i q) hr

theorem core_arithmetic_le_lem_432 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    wittSubspaceDef_682 ν r N (p * q) ≤ wittSubspaceDef_682 ν r N p * wittSubspaceDef_682 ν r N q := by
  unfold wittSubspaceDef_682
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  calc ∑ k ∈ range (N + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (N + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_lem_208 ν _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ ν (coeff i p) * ν (coeff (k - i) q) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ Ico i (N + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (N + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem core_arithmetic_le_lem_6692 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} (hp : constantCoeff p = 0)
    (q : PowerSeries R) :
    wittSubspaceDef_682 ν r (N + 1) (p * q) ≤ wittSubspaceDef_682 ν r (N + 1) p * wittSubspaceDef_682 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  rw [mul_assoc, core_arithmetic_eq_lem_24262, core_arithmetic_eq_lem_24262, mul_assoc]
  exact mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_432 ν hr N p' q) hr

theorem core_arithmetic_le_lem_4516 (hν : ν 1 ≤ 1) (hr : 0 ≤ r) (N n : ℕ) (p : PowerSeries R) :
    wittSubspaceDef_682 ν r N (p ^ n) ≤ wittSubspaceDef_682 ν r N p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact coeff_le_lem_124 ν hν N
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (core_arithmetic_le_lem_432 ν hr N _ _).trans (mul_le_mul_of_nonneg_right ih (coeff_le_lem_102 ν hr N p))

theorem core_arithmetic_eq_of_coeff_lem {N : ℕ} {p q : PowerSeries R} (h : ∀ k ≤ N, coeff k p = coeff k q) :
    wittSubspaceDef_682 ν r N p = wittSubspaceDef_682 ν r N q :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private theorem core_arithmetic_le_lem_1484 (hν : ν 1 ≤ 1) (hr : 0 ≤ r) {W V : PowerSeries R} (hWV : W * V = 1)
    (val_fld_3716 : constantCoeff W = 1) (hW : ∀ N, wittSubspaceDef_682 ν r N (W - 1) ≤ 1 / 2) (N : ℕ) :
    wittSubspaceDef_682 ν r N V ≤ 2 := by
  have hV : V = 1 - (W - 1) * V := by rw [sub_mul, hWV, one_mul]; ring
  have h0 : constantCoeff (W - 1) = 0 := by simp [val_fld_3716]
  induction N with
  | zero =>
    have hc : coeff 0 V = 1 := by
      have := congrArg constantCoeff hWV
      rw [map_mul, val_fld_3716, one_mul, map_one] at this
      simpa using this
    simp only [wittSubspaceDef_682, zero_add, range_one, sum_singleton, hc, pow_zero, mul_one]
    linarith
  | succ N ih =>
    rw [hV]
    calc wittSubspaceDef_682 ν r (N + 1) (1 - (W - 1) * V)
        ≤ wittSubspaceDef_682 ν r (N + 1) 1 + wittSubspaceDef_682 ν r (N + 1) ((W - 1) * V) := core_arithmetic_le_lem_352 ν hr _ _ _
      _ ≤ 1 + 1 / 2 * 2 := by
        refine add_le_add (coeff_le_lem_124 ν hν _) ?_
        refine (core_arithmetic_le_lem_6692 ν hr N h0 V).trans ?_
        exact mul_le_mul (hW _) ih (coeff_le_lem_102 ν hr _ _) (by norm_num)
      _ = 2 := by norm_num

theorem coeff_le_lem_128 (hν : ν 1 ≤ 1) (hr : 0 < r) {W V : PowerSeries R} (hWV : W * V = 1)
    (val_fld_3716 : constantCoeff W = 1) (hW : ∀ N, wittSubspaceDef_682 ν r N (W - 1) ≤ 1 / 2) (j n : ℕ) :
    ν (coeff n (W ^ j)) ≤ 2 ^ j / r ^ n ∧ ν (coeff n (V ^ j)) ≤ 2 ^ j / r ^ n := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : ∀ q : PowerSeries R, wittSubspaceDef_682 ν r n q ≤ 2 → ν (coeff n (q ^ j)) ≤ 2 ^ j / r ^ n := by
    intro q hq
    rw [le_div_iff₀ hrn]
    refine (coeff_le_lem_6 ν hr.le le_rfl _).trans ?_
    exact (core_arithmetic_le_lem_4516 ν hν hr.le n j q).trans
      (pow_le_pow_left₀ (coeff_le_lem_102 ν hr.le n q) hq j)
  refine ⟨key W ?_, key V (core_arithmetic_le_lem_1484 ν hν hr.le hWV val_fld_3716 hW n)⟩
  calc wittSubspaceDef_682 ν r n W = wittSubspaceDef_682 ν r n (1 + (W - 1)) := by rw [add_sub_cancel]
    _ ≤ wittSubspaceDef_682 ν r n 1 + wittSubspaceDef_682 ν r n (W - 1) := core_arithmetic_le_lem_6774  ν hr.le _ _ _
    _ ≤ 1 + 1 / 2 := add_le_add (coeff_le_lem_124 ν hν n) (hW n)
    _ ≤ 2 := by norm_num

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs362
