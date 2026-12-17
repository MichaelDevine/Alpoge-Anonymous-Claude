module

public import Proofs.Measure.MeasureFilterDistDefs2
public import Proofs.Measure.MeasureFilterDistLe18
import Proofs.Topology.TendstoNhdsFilterLe19

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_10020
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]
section Metric
omit [AuxNs355 X]
theorem dist_eq_of_nnreal_lem (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  aux_sym_10020.aux_sym_9889 a x y
@[simp] theorem nnreal_eq_zero_lem_2 (x : X) : (0 : ℝ≥0) • x = 0 := aux_sym_10020.zero_smul' x
@[simp] theorem eq_zero_of_nnreal_lem (a : ℝ≥0) : a • (0 : X) = 0 := AuxNs3948.eq_zero_of_nnreal_lem a
theorem aux_sym_6881 (x : X) : 0 ≤ aux_sym_2804 x := AuxNs3948.aux_sym_6881 x
@[simp] theorem aux_eq_zero_lem_2150 : aux_sym_2804 (0 : X) = 0 := AuxNs3948.aux_eq_zero_lem_2150
theorem aux_iff_lem_479 {x : X} : aux_sym_2804 x = 0 ↔ x = 0 := dist_eq_zero
theorem aux_eq_lem_14871 (a : ℝ≥0) (x : X) : aux_sym_2804 (a • x) = a * aux_sym_2804 x := AuxNs3948.aux_eq_lem_14871 a x
theorem aux_sym_876 (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := AuxNs3948.aux_sym_876 x y
theorem aux_sym_2604 (x : X) : aux_sym_6129 x x = aux_sym_2804 x ^ 2 := AuxNs3948.aux_sym_2604 x
@[simp] theorem aux_eq_zero_lem_235 (x : X) : aux_sym_6129 x 0 = 0 := AuxNs3948.aux_eq_zero_lem_235 x
@[simp] theorem aux_eq_zero_lem_1076 (x : X) : aux_sym_6129 0 x = 0 := AuxNs3948.aux_eq_zero_lem_1076 x
theorem dist_lem (x y : X) : dist x y ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 x y :=
  AuxNs3948.dist_lem x y
theorem aux_le_lem_2748 (x y : X) : |aux_sym_6129 x y| ≤ aux_sym_2804 x * aux_sym_2804 y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold aux_sym_6129 aux_sym_2804
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem continuous_lem_125 : Continuous fun p : X × X => aux_sym_6129 p.1 p.2 := by
  unfold aux_sym_6129 aux_sym_2804
  fun_prop
theorem continuous_lem_7 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := AuxNs3948.continuous_lem_7
theorem aux_eq_lem_12199 {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : aux_sym_6129 (f x) (f y) = aux_sym_6129 x y := by
  unfold aux_sym_6129 aux_sym_2804
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem aux_sym_3973 (a b : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) (b • y) = a * b * aux_sym_6129 x y :=
  AuxNs3948.aux_sym_3973 a b x y
theorem aux_lem_27896 (z x y : X) : aux_sym_6129 z x + aux_sym_6129 z y ≤ aux_sym_6129 z (x ⊞₂ y) := AuxNs3948.aux_lem_27896 z x y
theorem aux_eq_lem_15214 (x y : X) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 + 2 * aux_sym_6129 x y :=
  AuxNs3948.aux_eq_lem_15214 x y
theorem dist_lem_19 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  AuxNs3948.dist_lem_19 x y x' y'
theorem dist_eq_lem_127 (x y : X) : dist x (x ⊞₂ y) = aux_sym_2804 y := AuxNs3948.dist_eq_lem_127 x y
theorem dist_le_lem_38 (x x' y y' : X) : aux_sym_6129 x y - aux_sym_6129 x' y - aux_sym_6129 x y' + aux_sym_6129 x' y' ≤ dist x x' * dist y y' :=
  AuxNs3948.dist_le_lem_38 x x' y y'
theorem AuxNs938.aux_lem_58 {K : Set X} (h : AuxNs938 K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := AuxNs3948.aux_eq_lem_13955 h hx hy hz
theorem aux_sym_7494 (x y : X) : x ⊞₂ y = y ⊞₂ x := AuxNs3948.aux_sym_7494 x y
@[simp] theorem aux_sym_4274 (x : X) : x ⊞₂ 0 = x := AuxNs3948.aux_sym_4274 x
@[simp] theorem aux_sym_3680 (x : X) : 0 ⊞₂ x = x := by rw [aux_sym_7494, aux_sym_4274]
theorem aux_sym_7451 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := AuxNs3948.aux_sym_7451 a x y
theorem aux_sym_2792 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  AuxNs3948.aux_sym_2792 a b x
theorem aux_eq_lem_12994 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • AuxNs355.aux_sym_3431 x y t = AuxNs355.aux_sym_3431 (a • x) (a • y) t := AuxNs3948.aux_eq_lem_12994 a x y ht
theorem aux_eq_lem_15348 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    AuxNs355.aux_sym_3431 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := AuxNs3948.aux_eq_lem_15348 x y ht
theorem nnreal_eq_lem_27 (x y : X) : AuxNs355.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem dist_le_lem_5 (x y y' : X) : aux_sym_6129 x y - aux_sym_6129 x y' ≤ aux_sym_2804 x * dist y y' := by
  simpa [aux_sym_2804] using dist_le_lem_38 x 0 y y'
theorem aux_le_lem_3977 (x y y' : X) : |aux_sym_6129 x y - aux_sym_6129 x y'| ≤ aux_sym_2804 x * dist y y' :=
  abs_sub_le_iff.mpr ⟨dist_le_lem_5 x y y', dist_comm y y' ▸ dist_le_lem_5 x y' y⟩
theorem aux_sym_1725 (a : ℝ≥0) (x y : X) : aux_sym_6129 (a • x) y = a * aux_sym_6129 x y :=
  AuxNs3948.aux_sym_1725 a x y
theorem eq_of_nnreal_lem_359 (a : ℝ≥0) (x y : X) : aux_sym_6129 x (a • y) = a * aux_sym_6129 x y :=
  AuxNs3948.eq_of_nnreal_lem_359 a x y
theorem aux_lem_5031 (z : X) : AuxNs355.auxDef_7301 (aux_sym_6129 z) := AuxNs3948.aux_lem_5031 z
theorem continuous_lem_69 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := AuxNs3948.continuous_lem_69
theorem aux_eq_lem_16131 {w x y : X} (h : aux_sym_2804 w ≤ aux_sym_2804 (x ⊞₂ y)) (h' : aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ aux_sym_6129 w x + aux_sym_6129 w y) :
    w = x ⊞₂ y := AuxNs3948.aux_eq_lem_16131 h h'

theorem eq_of_dist_nnreal_lem_2 {Y : Type*} [MetricSpace Y] [aux_sym_10020 Y] [AuxNs355 Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := AuxNs355.dist_le_lem_113 x y x
  have hy := AuxNs355.dist_le_lem_113 x y y
  have hp := AuxNs355.dist_le_lem_113 (f x) (f y) (f (AuxNs355.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (AuxNs355.mid x y) x) 2
  have aux_sym_1247 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (AuxNs355.mid x y) y) 2
  simp [h, dist_comm (AuxNs355.mid x y), dist_comm y x] at l1 aux_sym_1247 hx hy hp
  have hm : f (AuxNs355.mid x y) = AuxNs355.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem of_nnreal_lem_23 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : AuxNs355.AuxNs2188 K := fun x hx y hy t ht => by
  rw [aux_eq_lem_15348 x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem mem_of_nnreal_lem_8 {K : Set X} (h : AuxNs355.AuxNs2188 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ AuxNs3948.aux_lem_11376)
theorem le_of_nnreal_lem_60 {K : Set X} (h : AuxNs355.AuxNs2133 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    aux_sym_6129 z (AuxNs355.proj K z) = aux_sym_2804 (AuxNs355.proj K z) ^ 2 ∧
      ∀ u ∈ K, aux_sym_6129 z u ≤ aux_sym_6129 (AuxNs355.proj K z) u :=
  AuxNs3948.le_of_nnreal_lem_60 h hs z
theorem sum_le_of_finset_lem_20 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * aux_sym_6129 (x i) u ≤ aux_sym_6129 (AuxNs355.finsetDef_384 s w x) u) ∧
      ∑ i ∈ s, w i * aux_sym_6129 (x i) (AuxNs355.finsetDef_384 s w x) = aux_sym_2804 (AuxNs355.finsetDef_384 s w x) ^ 2 :=
  AuxNs3948.sum_le_of_finset_lem_20 s w x h0 h1
theorem nnreal_eq_lem_61 (x : ℕ → X) (n : ℕ) :
    AuxNs355.auxDef_12919 x n = ((n : ℝ≥0) + 1)⁻¹ • aux_sym_5842 x (n + 1) :=
  AuxNs3948.nnreal_eq_lem_61 x n
theorem finset_sum_le_lem_19 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, aux_sym_6129 z (x i) ≤ aux_sym_6129 z (aux_sym_5842 x n) :=
  AuxNs3948.finset_sum_le_lem_19 z x n
theorem dist_nnreal_lem_4 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  AuxNs3948.dist_nnreal_lem_4 V x y
theorem nnreal_lem_31 (x : X) : AuxNs355.AuxNs2942 (fun t : ℝ≥0 => t • x) (aux_sym_2804 x) := fun s t =>
  (aux_sym_10020.dist_nnreal_fld s t x).trans (mul_comm _ _)
theorem aux_eq_lem_14291 (x n : X) : AuxNs355.aux_sym_5047 (fun t : ℝ≥0 => t • x) n = aux_sym_6129 x n :=
  AuxNs3948.aux_eq_lem_14291 x n
end aux_sym_10020

end aux_sym_4249
