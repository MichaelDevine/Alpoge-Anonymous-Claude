module

public import Proofs.Measure.MeasureIntegrableIntegralLe53
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace AuxNs549

section Lattice
variable {L : Type} [aux_sym_7861 L] {δ : ℝ}

def aux_sym_2751 (hδ : 0 < δ) (w : aux_sym_6440 L) : aux_sym_6440 L := ((1 / 2 : ℝ≥0) • w).aux_decl_82 δ 0 hδ
def aux_sym_7473 (hδ : 0 < δ) (w : aux_sym_6440 L) : aux_sym_6440 L :=
  (((1 / 2 : ℝ≥0) • w).aux_sym_366 (δ / 2)).aux_decl_82 δ 0 hδ

theorem aux_eq_lem_4549 (hδ : 0 < δ) (w : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_2751 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [aux_sym_2751, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_10291 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem aux_eq_lem_12676 (hδ : 0 < δ) (w : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_7473 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [aux_sym_7473, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem aux_eq_lem_8793 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem aux_lem_28889 (hδ : 0 < δ) {r : ℕ} {w y : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    AuxNs3783 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem aux_lem_6667 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    AuxNs3783 (aux_sym_2751 hδ w) δ (r * δ) :=
  aux_lem_28889 hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [aux_eq_lem_4549, sub_zero]
theorem aux_lem_4895 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    AuxNs3783 (aux_sym_7473 hδ w) δ (r * δ) :=
  aux_lem_28889 hδ hw (j := 1) zero_le_one le_rfl (aux_eq_lem_12676 hδ w)
theorem finset_sum_mem_lem (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem integral_eq_lem_118 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((aux_sym_2751 hδ w).step a)) + ∫ a, χ ((aux_sym_7473 hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := finset_sum_mem_lem (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(aux_lem_6667 hδ hw).integral_lem_8 hδ χ h₀ h₁ le_rfl,
    (aux_lem_4895 hδ hw).integral_lem_8 hδ χ h₀ h₁ le_rfl,
    hw.integral_lem_8 hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [aux_eq_lem_4549, aux_eq_lem_8793 hδ]
  · rw [aux_eq_lem_12676, aux_eq_lem_8793 hδ]
theorem nnreal_eq_lem_83 (y z : aux_sym_6440 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : aux_sym_127 L = 1)
include hm

theorem aux_le_lem_1802 (hδ : 0 < δ) (x : aux_sym_6440 L) : aux_sym_2804 (x.aux_decl_82 δ 0 hδ).aux_sym_2728 ≤ aux_sym_2804 x.aux_sym_2728 + δ := by
  have h₁ := aux_sym_6440.dist_le_lem_184 hm (x.aux_decl_82 δ 0 hδ) x
  have h₂ := aux_sym_6440.dist_le_lem_299 hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.aux_decl_82 δ 0 hδ).aux_sym_2728 x.aux_sym_2728 0
  simp only [aux_sym_2804]
  linarith
theorem aux_le_lem_3027 {y : aux_sym_6440 L} {R : ℝ} (hR : 0 ≤ R) (hy : AuxNs3783 y δ R) : aux_sym_2804 y.aux_sym_2728 ≤ R :=
  (aux_sym_6440.aux_le_lem_2853 hm y).trans <| (sq_le_sq₀ (aux_sym_6881 y) hR).1 <| by
    simpa [hm] using aux_sym_6440.aux_le_lem_8212 hy.2.1 hy.2.2
theorem dist_le_lem_303 {y z u : aux_sym_6440 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R) (hu : aux_sym_2804 u.aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ) :
    aux_sym_2804 u.aux_sym_2728 ^ 2 ≤ (aux_sym_2804 y.aux_sym_2728 ^ 2 + aux_sym_2804 z.aux_sym_2728 ^ 2) / 2 - dist y.aux_sym_2728 z.aux_sym_2728 ^ 2 / 4 + 3 * R * δ := by
  have hc := aux_sym_6440.dist_le_lem_272 hm y z
  have ny := aux_le_lem_3027 hm (hδ.le.trans hR) hy
  have nz := aux_le_lem_3027 hm (hδ.le.trans hR) hz
  have u₀ := aux_sym_6881 u.aux_sym_2728
  have aux_sym_6506 : aux_sym_2804 (mid y z).aux_sym_2728 ≤ R := (sq_le_sq₀ (aux_sym_6881 _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.aux_sym_2728 z.aux_sym_2728), aux_sym_6881 y.aux_sym_2728, aux_sym_6881 z.aux_sym_2728])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right aux_sym_6506 hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem aux_le_lem_8259 (hδ : 0 < δ) (y z : aux_sym_6440 L) :
    aux_sym_2804 (aux_sym_2751 hδ (y ⊞₂ z)).aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ := by
  rw [aux_sym_2751, nnreal_eq_lem_83]
  exact aux_le_lem_1802 hm hδ _
theorem aux_le_lem_10595 (hδ : 0 < δ) (y z : aux_sym_6440 L) :
    aux_sym_2804 (aux_sym_7473 hδ (y ⊞₂ z)).aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ := by
  rw [aux_sym_7473, nnreal_eq_lem_83]
  simpa only [aux_sym_6440.aux_eq_lem_14391 hm] using aux_le_lem_1802 hm hδ ((mid y z).aux_sym_366 (δ / 2))
end Lattice

variable {A : aux_sym_279} (d : AuxNs273 A) (ν : A.AuxNs3)

def aux_sym_6503 (A : aux_sym_279) (δ R : ℝ) : Set A.M.F := {y | A.AuxNs1526 y ∧ AuxNs3783 y δ R}

def aux_sym_18 (Λ : ℝ) (y : A.M.F) : ℝ := -d.aux_sym_7532 ν y - Λ / 2 * aux_sym_2804 y.aux_sym_2728 ^ 2

theorem aux_sym_1852 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
theorem aux_lem_14489 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w) : A.AuxNs1526 (aux_sym_2751 hδ w) :=
  (aux_sym_7538.smul _).aux_decl_82 0 hδ
theorem aux_lem_30913 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w) : A.AuxNs1526 (aux_sym_7473 hδ w) :=
  ((aux_sym_7538.smul _).aux_sym_366 _).aux_decl_82 0 hδ
theorem aux_eq_lem_15250 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w)
    (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    d.aux_sym_7532 ν (aux_sym_2751 hδ w) + d.aux_sym_7532 ν (aux_sym_7473 hδ w) = d.aux_sym_7532 ν w := by
  have h := integral_eq_lem_118 hδ hw (d.logSumDef_23 ν) (d.aux_eq_zero_lem_23 ν) (d.aux_eq_zero_lem_1733 ν)
  rw [d.integral_eq_lem_63 ν (aux_lem_14489 hδ aux_sym_7538), d.integral_eq_lem_63 ν (aux_lem_30913 hδ aux_sym_7538),
    d.integral_eq_lem_63 ν aux_sym_7538]
  linarith
theorem dist_log_le_lem_45 {C δ Λ : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ aux_sym_6503 A δ (r * δ)) (hz : z ∈ aux_sym_6503 A δ (r * δ)) :
    ∃ u ∈ aux_sym_6503 A δ (r * δ), (aux_sym_18 d ν Λ y + aux_sym_18 d ν Λ z) / 2 + Λ * dist y.aux_sym_2728 z.aux_sym_2728 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ aux_sym_18 d ν Λ u := by
  obtain ⟨aux_sym_10730, my⟩ := hy
  obtain ⟨aux_sym_403, aux_sym_7331⟩ := hz
  have hm := aux_sym_1852 A
  have aux_sym_7538 := aux_sym_10730.box aux_sym_403
  have aux_sym_4542 := my.box hδ aux_sym_7331
  have hb := d.log_le_lem_594 ν hC hδ hr aux_sym_10730 aux_sym_403 my aux_sym_7331
  have hs := aux_eq_lem_15250 d ν hδ aux_sym_7538 aux_sym_4542
  have ne := mul_le_mul_of_nonneg_left
    (dist_le_lem_303 hm hδ hr my aux_sym_7331 (aux_le_lem_8259 hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (dist_le_lem_303 hm hδ hr my aux_sym_7331 (aux_le_lem_10595 hm hδ y z)) hΛ
  by_cases h : aux_sym_18 d ν Λ (aux_sym_7473 hδ (y ⊞₂ z)) ≤ aux_sym_18 d ν Λ (aux_sym_2751 hδ (y ⊞₂ z))
  · refine ⟨_, ⟨aux_lem_14489 hδ aux_sym_7538, aux_lem_6667 hδ aux_sym_4542⟩, ?_⟩
    simp only [aux_sym_18] at h ⊢
    linarith
  · refine ⟨_, ⟨aux_lem_30913 hδ aux_sym_7538, aux_lem_4895 hδ aux_sym_4542⟩, ?_⟩
    simp only [aux_sym_18] at h ⊢
    linarith
end AuxNs549
end aux_sym_4249
