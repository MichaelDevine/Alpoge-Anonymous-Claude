module

public import Proofs.Measure.MeasureTendstoNhdsLe6
import Proofs.Metric.DistFinsetSum3
import Proofs.Metric.DistFinsetCardMem2
import Proofs.Topology.FilterDistNnreal2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem dist_sum_le_lem_8 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  aux_le_lem_6038 x
theorem aux_sym_9358 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (auxDef_12919 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  dist_card_le_lem_12 y n
theorem dist_le_lem_324 {K : Set X} (h : AuxNs2133 K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (aux_lem_5750 h y).2 (proj K u) (aux_sym_5184 h u)
  have h_step_30468 := aux_sym_1413 u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (aux_lem_19695 h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem dist_le_of_finset_lem_11 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : AuxNs958 K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.aux_sym_5184 S T (proj (K T) y) (aux_sym_5184 (h.cc T) y)
  have h1 := dist_le_lem_261 (h.cc (S ∩ T)) y hb
  have h2 := dist_le_lem_324 (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem aux_lem_19220 {γ : ℝ≥0 → X} {c : ℝ} (h : AuxNs2942 γ c) : auxDef_7301 (aux_sym_5047 γ) :=
  h.aux_lem_16195
theorem dist_le_lem_25 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (auxDef_12919 x n) (auxDef_12919 y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [aux_eq_lem_9579, aux_eq_lem_9579]
    have hm := aux_mem_lem_763 n
    refine (dist_le_lem_92 _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem aux_mem_lem_418 {K : Set X} (hK : AuxNs2188 K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    auxDef_12919 x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [aux_eq_lem_9579]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (aux_mem_lem_763 n)
theorem aux_eq_lem_12222 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (auxDef_12919 x n) = auxDef_12919 (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [aux_eq_lem_9579, aux_eq_lem_9579, aux_eq_lem_5521 hf _ _ (aux_mem_lem_763 n), ih]
theorem dist_le_lem_186 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (auxDef_12919 x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (auxDef_12919 x i) (x (i + 1)) ^ 2) :
    dist (auxDef_12919 x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [auxDef_12919] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := dist_le_lem_336 (aux_mem_lem_763 n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [aux_eq_lem_9579]
    have := aux_le_lem_686 n hD (hs.trans (by gcongr))
    simpa using this
end AuxNs355

end aux_sym_4249
