module

public import Proofs.Measure.MeasureIntegrableIntegral25
public import Proofs.Measure.MeasureMatrixEventuallyMem
public import Proofs.Measure.MeasureFilterDistEqZero2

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
def aux_sym_7473 (hδ : 0 < δ) (w : aux_sym_6440 L) : aux_sym_6440 L := (((1 / 2 : ℝ≥0) • w).aux_sym_366 (δ / 2)).aux_decl_82 δ 0 hδ

theorem aux_eq_lem_4549 (hδ : 0 < δ) (w : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_2751 hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [aux_sym_2751, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_10291 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem aux_eq_lem_12676 (hδ : 0 < δ) (w : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_7473 hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [aux_sym_7473, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem aux_eq_lem_8793 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem aux_lem_28889 (hδ : 0 < δ) {r : ℕ} {w y : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : AuxNs3783 y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, aux_eq_lem_8793 hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, aux_eq_lem_8793 hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem aux_lem_6667 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    AuxNs3783 (aux_sym_2751 hδ w) δ (r * δ) :=
  aux_lem_28889 hδ hw le_rfl zero_le_one fun a => by rw [aux_eq_lem_4549, sub_zero]

theorem aux_lem_4895 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    AuxNs3783 (aux_sym_7473 hδ w) δ (r * δ) :=
  aux_lem_28889 hδ hw zero_le_one le_rfl (aux_eq_lem_12676 hδ w)

theorem finset_sum_mem_lem (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_eq_lem_118 (hδ : 0 < δ) {r : ℕ} {w : aux_sym_6440 L} (hw : AuxNs3783 w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((aux_sym_2751 hδ w).step a)) + ∫ a, χ ((aux_sym_7473 hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(aux_lem_6667 hδ hw).integral_lem_8 hδ χ h₀ h₁ le_rfl, (aux_lem_4895 hδ hw).integral_lem_8 hδ χ h₀ h₁ le_rfl,
    hw.integral_lem_8 hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← finset_sum_mem_lem (fun i => χ (w.step (i * δ))) r]
  simp only [aux_eq_lem_4549, aux_eq_lem_12676, aux_eq_lem_8793 hδ]

theorem nnreal_eq_lem_83 (y z : aux_sym_6440 L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : aux_sym_127 L = 1)
include hm

theorem aux_le_lem_1802 (hδ : 0 < δ) (x : aux_sym_6440 L) : aux_sym_2804 (x.aux_decl_82 δ 0 hδ).aux_sym_2728 ≤ aux_sym_2804 x.aux_sym_2728 + δ := by
  have aux_sym_3679 := (aux_sym_6440.dist_le_lem_184 hm _ _).trans (aux_sym_6440.dist_le_lem_299 (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at aux_sym_3679
  linarith [dist_triangle (x.aux_decl_82 δ 0 hδ).aux_sym_2728 x.aux_sym_2728 0, show aux_sym_2804 x.aux_sym_2728 = dist x.aux_sym_2728 0 from rfl,
    show aux_sym_2804 (x.aux_decl_82 δ 0 hδ).aux_sym_2728 = dist (x.aux_decl_82 δ 0 hδ).aux_sym_2728 0 from rfl]

theorem aux_le_lem_3027 {y : aux_sym_6440 L} {R : ℝ} (hR : 0 ≤ R) (hy : AuxNs3783 y δ R) : aux_sym_2804 y.aux_sym_2728 ≤ R := by
  have := aux_sym_6440.aux_le_lem_8212 hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (aux_sym_6440.aux_le_lem_2853 hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem dist_le_lem_303 {y z u : aux_sym_6440 L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : AuxNs3783 y δ R) (hz : AuxNs3783 z δ R)
    (hu : aux_sym_2804 u.aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ) :
    aux_sym_2804 u.aux_sym_2728 ^ 2 ≤ (aux_sym_2804 y.aux_sym_2728 ^ 2 + aux_sym_2804 z.aux_sym_2728 ^ 2) / 2 - dist y.aux_sym_2728 z.aux_sym_2728 ^ 2 / 4 + 3 * R * δ := by
  have aux_sym_7579 : 0 ≤ R := hδ.le.trans hR
  have cn := aux_sym_6440.dist_le_lem_272 hm y z
  have ry := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_3027 hm aux_sym_7579 hy) 2
  have aux_sym_8374 := pow_le_pow_left₀ (aux_sym_6881 _) (aux_le_lem_3027 hm aux_sym_7579 hz) 2
  have aux_sym_5985 : aux_sym_2804 (mid y z).aux_sym_2728 ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.aux_sym_2728 z.aux_sym_2728)]) aux_sym_7579).2
  have := pow_le_pow_left₀ (aux_sym_6881 _) hu 2
  nlinarith

theorem aux_le_lem_8259 (hδ : 0 < δ) (y z : aux_sym_6440 L) : aux_sym_2804 (aux_sym_2751 hδ (y ⊞₂ z)).aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ := by
  rw [aux_sym_2751, nnreal_eq_lem_83]; exact aux_le_lem_1802 hm hδ _

theorem aux_le_lem_10595 (hδ : 0 < δ) (y z : aux_sym_6440 L) : aux_sym_2804 (aux_sym_7473 hδ (y ⊞₂ z)).aux_sym_2728 ≤ aux_sym_2804 (mid y z).aux_sym_2728 + δ := by
  rw [aux_sym_7473, nnreal_eq_lem_83, ← aux_sym_6440.aux_eq_lem_14391 hm (mid y z) (δ / 2)]; exact aux_le_lem_1802 hm hδ _
end Lattice

variable {A : aux_sym_279} (d : AuxNs273 A) (ν : A.AuxNs3)

def aux_sym_6503 (A : aux_sym_279) (δ R : ℝ) : Set A.M.F := {y | A.AuxNs1526 y ∧ AuxNs3783 y δ R}

def aux_sym_18 (Λ : ℝ) (y : A.M.F) : ℝ := -d.aux_sym_7532 ν y - Λ / 2 * aux_sym_2804 y.aux_sym_2728 ^ 2

theorem aux_sym_1852 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass

theorem aux_lem_14489 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w) : A.AuxNs1526 (aux_sym_2751 hδ w) :=
  (aux_sym_7538.smul _).aux_decl_82 0 hδ

theorem aux_lem_30913 {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w) : A.AuxNs1526 (aux_sym_7473 hδ w) :=
  ((aux_sym_7538.smul _).aux_sym_366 _).aux_decl_82 0 hδ

theorem aux_eq_lem_15250 {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (aux_sym_7538 : A.AuxNs1526 w) (hw : AuxNs3783 w δ (r * δ + r * δ)) :
    d.aux_sym_7532 ν (aux_sym_2751 hδ w) + d.aux_sym_7532 ν (aux_sym_7473 hδ w) = d.aux_sym_7532 ν w := by
  rw [d.integral_eq_lem_63 ν aux_sym_7538, d.integral_eq_lem_63 ν (aux_lem_14489 hδ aux_sym_7538), d.integral_eq_lem_63 ν (aux_lem_30913 hδ aux_sym_7538),
    ← integral_eq_lem_118 hδ hw (d.logSumDef_23 ν) (d.aux_eq_zero_lem_23 ν) (d.aux_eq_zero_lem_1733 ν), neg_add]

theorem dist_log_le_lem_45 {C δ Λ : ℝ} (hC : d.logDef_47 C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ aux_sym_6503 A δ (r * δ)) (hz : z ∈ aux_sym_6503 A δ (r * δ)) :
    ∃ u ∈ aux_sym_6503 A δ (r * δ), (aux_sym_18 d ν Λ y + aux_sym_18 d ν Λ z) / 2 + Λ * dist y.aux_sym_2728 z.aux_sym_2728 ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ aux_sym_18 d ν Λ u := by
  have aux_sym_7538 := hy.1.box hz.1
  have hw := AuxNs3783.box hδ hy.2 hz.2
  have box := d.log_le_lem_594 ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have aux_sym_1709 := aux_eq_lem_15250 d ν hδ aux_sym_7538 hw
  have even := mul_le_mul_of_nonneg_left
    (dist_le_lem_303 (aux_sym_1852 A) hδ hr hy.2 hz.2 (aux_le_lem_8259 (aux_sym_1852 A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (dist_le_lem_303 (aux_sym_1852 A) hδ hr hy.2 hz.2 (aux_le_lem_10595 (aux_sym_1852 A) hδ y z)) hΛ
  rcases le_total (d.aux_sym_7532 ν (aux_sym_2751 hδ (y ⊞₂ z))) (d.aux_sym_7532 ν (aux_sym_7473 hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨aux_lem_14489 hδ aux_sym_7538, aux_lem_6667 hδ hw⟩, ?_⟩
    simp only [aux_sym_18]
    linarith
  · refine ⟨_, ⟨aux_lem_30913 hδ aux_sym_7538, aux_lem_4895 hδ hw⟩, ?_⟩
    simp only [aux_sym_18]
    linarith

end AuxNs549
end aux_sym_4249
