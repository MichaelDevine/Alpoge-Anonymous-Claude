import Proofs.General.TraceCardEq
import Proofs.Measure.MeasureFilterDist14

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

section
variable {A : aux_sym_279} {d : AuxNs273 A}

private theorem aux_lem_7496 (U : A.M.Sub Unit) : aux_sym_10033.AuxNs2652 (aux_sym_6440.aux_sym_294 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, aux_sym_6440.aux_eq_lem_13615 U (by norm_num),
    aux_sym_6440.aux_eq_lem_12890 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [aux_sym_6440.aux_sym_4019, h₀, h₁]

private theorem nnreal_eq_lem_10 (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.aux_sym_2338 (N : ℝ≥0) 0 y

private theorem aux_le_lem_6019 {y : A.M.F} {R : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.finset_sum_eq_lem_72 (aux_sym_279.AuxNs3.triv A) aux_sym_10730 hy
  simp only [d.aux_eq_lem_2290, d.aux_eq_lem_12969] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (aux_sym_10730.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.aux_eq_zero_lem_858, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.aux_lem_32774, neg_zero]

private theorem log_le_lem_878 {C : ℝ} (hC : d.logDef_47 C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.aux_eq_lem_2290] using d.log_le_lem_594 (aux_sym_279.AuxNs3.triv A) hC one_pos
    (by exact_mod_cast hR) aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy) (aux_iff_lem_984.2 hz)

end

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}

namespace AuxNs6394
variable (h : K.AuxNs6394)
include h

private theorem log_le_lem_141 :
    K.level.aux_sym_9884 * K.level.aux_sym_1745 * Real.log (2 * K.level.aux_sym_1745 / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.aux_sym_9884 := K.level.aux_sym_9712.nonneg
  have aux_sym_6736 : (1 : ℝ) ≤ K.level.aux_sym_1745 := by exact_mod_cast K.level.fld_1139
  have aux_sym_6360 : Real.log (2 * K.level.aux_sym_1745 / 1) ≤ 2 * K.level.aux_sym_1745 := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.aux_sym_9884 * K.level.aux_sym_1745 * Real.log (2 * K.level.aux_sym_1745 / 1)
      ≤ K.level.aux_sym_9884 * K.level.aux_sym_1745 * (2 * K.level.aux_sym_1745) := by gcongr
    _ = 2 * K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.aux_sym_2476
    _ ≤ K.J := div_le_self h.aux_lt_lem_956.le (h.aux_le_lem_4665 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem aux_lem_5502 {y : A.M.F} {c : ℕ} (hy : aux_sym_10033.AuxNs2652 y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : aux_sym_10033.AuxNs2652 y K.level.aux_sym_1745 :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem aux_le_lem_5710 {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.aux_lt_lem_170 i).le h_step_16186))
    h.aux_lt_lem_780.le

private theorem aux_le_lem_853 {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.aux_lt_lem_780
  gcongr
  exact h.aux_le_lem_5674

end AuxNs6394

theorem AuxNs1251.low (h : K.AuxNs6394) {c : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y)
    (hc : c ≤ K.Q ^ 60) : K.level.AuxNs4488 y :=
  ⟨hy.1, h.aux_lem_5502 hy.2.1 hc,
    hy.2.2.trans ((h.aux_le_lem_5710 (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem AuxNs1251.aux_lem_30855 (h : K.AuxNs6394) {c : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y)
    (hc : c ≤ K.Q ^ 10) : K.AuxNs3167 y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.aux_le_lem_5710 (by exact_mod_cast hc))⟩

theorem AuxNs3167.low (h : K.AuxNs6394) {y : A.M.F} (hy : K.AuxNs3167 y) : K.level.AuxNs4488 y :=
  ⟨hy.1, h.aux_lem_5502 hy.2.1 (Nat.pow_le_pow_right (by have := h.fld_374; omega) (by norm_num)),
    hy.2.2.trans ((h.aux_le_lem_853 (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem AuxNs1251.mono (h : K.AuxNs6394) {c c' : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y)
    (hc : c ≤ c') : K.AuxNs1251 c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.aux_lt_lem_780.le)⟩

theorem aux_eq_lem_8202 (g : aux_sym_4202) {y : A.M.F} (hy : A.AuxNs1526 y) : d.D (g • y) = d.D y :=
  d.aux_eq_lem_5493 g hy

theorem aux_eq_lem_16174 (g : aux_sym_4202) {y : A.M.F} (hy : A.AuxNs1526 y) : aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 :=
  AuxNs549.aux_eq_lem_4066 g y

theorem AuxNs1251.smul (h : K.AuxNs6394) (g : aux_sym_4202) {c : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y) :
    K.AuxNs1251 c (g • y) :=
  ⟨hy.1.aux_sym_192 g, AuxNs2793.aux_lem_1490 hy.2.1 g, (d.aux_eq_lem_5493 g hy.1).trans_le hy.2.2⟩

theorem AuxNs1034.smul (h : K.AuxNs6394) (g : aux_sym_4202) {y : A.M.F} (hf : A.AuxNs1526 y) (hy : K.AuxNs1034 y) :
    K.AuxNs1034 (g • y) :=
  ⟨AuxNs2793.aux_lem_1490 hy.1 g, (d.aux_eq_lem_5493 g hf).trans_le hy.2⟩

theorem AuxNs3167.smul (h : K.AuxNs6394) (g : aux_sym_4202) {y : A.M.F} (hy : K.AuxNs3167 y) :
    K.AuxNs3167 (g • y) :=
  ⟨hy.1.aux_sym_192 g, AuxNs2793.aux_lem_1490 hy.2.1 g, (d.aux_eq_lem_5493 g hy.1).trans_le hy.2.2⟩

theorem AuxNs1251.aux_sym_5842 (h : K.AuxNs6394) {c c' : ℕ} {y y' : A.M.F} (hy : K.AuxNs1251 c y)
    (hy' : K.AuxNs1251 c' y') (hc : c + c' ≤ K.Q ^ 60) : K.AuxNs1251 (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨aux_sym_10730, hI, hD⟩ := hy
  obtain ⟨h_step_11047, hI', hD'⟩ := hy'
  have hB := log_le_lem_878 K.level.aux_sym_9712.box K.level.fld_1139 aux_sym_10730 h_step_11047
    (h.aux_lem_5502 hI ((Nat.le_add_right _ _).trans hc))
    (h.aux_lem_5502 hI' ((Nat.le_add_left _ _).trans hc))
  have aux_sym_9945 := h.log_le_lem_141
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨aux_sym_10730.box h_step_11047, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem AuxNs1251.aux_lem_143 (h : K.AuxNs6394) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y) :
    K.AuxNs1251 (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [nnreal_eq_lem_10, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem AuxNs1034.nnreal_lem_61 (h : K.AuxNs6394) {y : A.M.F} (hf : A.AuxNs1526 y)
    (hy : K.AuxNs1034 y) : K.AuxNs1251 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, nnreal_eq_lem_10]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem AuxNs1251.aux_sym_302 (h : K.AuxNs6394) {c : ℕ} {y : A.M.F} (hy : K.AuxNs1251 c y) (l : ℤ) :
    A.AuxNs457 (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (aux_le_lem_6019 hy.1 hy.2.1 l).trans hy.2.2⟩

theorem nnreal_lem_14 (h : K.AuxNs6394) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.AuxNs457 T) (aux_sym_8921 : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.AuxNs1251 1 x) :
    K.AuxNs3167 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ∧ K.AuxNs3167 (x ⊞₂ (N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := by
  obtain ⟨fx, h_step_52395, h_step_14152⟩ := hx
  have aux_sym_1531 := h.aux_lt_lem_780
  have h_step_16186 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  have aux_sym_4002 : A.AuxNs1526 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) := (aux_sym_279.AuxNs1526.aux_sym_294 hT).smul _
  have h_step_33445 : aux_sym_10033.AuxNs2652 ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T : A.M.F) (N * 1) := (aux_lem_7496 T).smul N
  have h_step_32482 : d.D ((N : ℝ≥0) • aux_sym_6440.aux_sym_294 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.aux_lt_lem_170 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [nnreal_eq_lem_10, d.aux_eq_lem_1792]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have h_step_33051 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.aux_le_lem_8804 (i := 0) (j := 10) (by norm_num))
  have h_step_41978 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨aux_sym_4002, h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_41978),
    h_step_32482.trans (h.aux_le_lem_853 (by norm_num))⟩, ?_⟩
  have h_step_51529 : K.ρ ≤ K.level.aux_sym_1745 :=
    (Nat.le_mul_of_pos_left _ (h.aux_le_lem_542 60)).trans h.low.1
  have hB := log_le_lem_878 K.level.aux_sym_9712.box K.level.fld_1139 fx aux_sym_4002
    (h_step_52395.mono (by rw [one_mul]; exact h_step_51529)) (h_step_33445.mono (by rw [mul_one]; exact hN.trans h_step_51529))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_step_33051
  refine ⟨fx.box aux_sym_4002, (h_step_52395.box h_step_33445).mono (by omega), ?_⟩
  have aux_sym_9945 := h.log_le_lem_141
  have aux_sym_918 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left aux_sym_1531.le (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_4665 9) h_step_16186)
  have h_step_46354 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.aux_le_lem_5181 (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at h_step_14152
  linarith

theorem aux_lem_14933 (h : K.AuxNs6394) : K.AuxNs1251 0 0 :=
  ⟨aux_sym_279.AuxNs1526.aux_sym_256, by rw [zero_mul]; exact aux_sym_10033.AuxNs2652.aux_sym_256,
    by rw [d.aux_lem_13119, Nat.cast_zero, zero_mul]⟩

end AuxNs3387

end aux_sym_4781.AuxStruct286
