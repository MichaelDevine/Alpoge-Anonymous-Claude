module
public import Proofs.AbelianHeights.WittSubspaceNs746Mass2

@[expose] public section

noncomputable section
namespace Corollaries.WittSubspaceNs746
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem artin_galois_ne_zero_lem_4 (hx : x ≠ 0) (hy : y ≠ 0) : nat_deg_exists_lem v (x * y) = nat_deg_exists_lem v x + nat_deg_exists_lem v y := by
  rw [nat_deg_exists_lem, nat_deg_exists_lem, nat_deg_exists_lem, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem artin_galois_eq_lem_9850 (x : K) : nat_deg_exists_lem v x⁻¹ = -nat_deg_exists_lem v x := by rw [nat_deg_exists_lem, nat_deg_exists_lem, map_inv₀, WithZero.log_inv]

theorem sum_prod_ne_zero_lem_10 (hx : x ≠ 0) (hy : y ≠ 0) : nat_deg_exists_lem v (x / y) = nat_deg_exists_lem v x - nat_deg_exists_lem v y := by
  rw [div_eq_mul_inv, artin_galois_ne_zero_lem_4 v hx (inv_ne_zero hy), artin_galois_eq_lem_9850, sub_eq_add_neg]

theorem artin_galois_eq_lem_102 (x : K) : nat_deg_exists_lem v (-x) = nat_deg_exists_lem v x := by rw [nat_deg_exists_lem, nat_deg_exists_lem, v.map_neg]

theorem core_arithmetic_iff_lem_450 (hx : x ≠ 0) (m : ℤ) : m ≤ nat_deg_exists_lem v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [nat_deg_exists_lem, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem sum_iff_lem_56 (hx : x ≠ 0) : nat_deg_exists_lem v x = 0 ↔ v x = 1 := by
  rw [nat_deg_exists_lem, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem sum_le_lem_450 {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ nat_deg_exists_lem v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ nat_deg_exists_lem v (∑ i ∈ s, z i) := by
  refine (core_arithmetic_iff_lem_450 v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (core_arithmetic_iff_lem_450 v hz m).1 (h i hi hz)

theorem core_arithmetic_eq_lem_19856 (hx : x ≠ 0) (hy : y ≠ 0) (h : nat_deg_exists_lem v x < nat_deg_exists_lem v y) : x + y ≠ 0 ∧ nat_deg_exists_lem v (x + y) = nat_deg_exists_lem v x := by
  have core_arithmetic_eq_lem_15176 : v y < v x := by
    rw [nat_deg_exists_lem, nat_deg_exists_lem, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left core_arithmetic_eq_lem_15176
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [nat_deg_exists_lem, nat_deg_exists_lem, this]⟩

theorem core_arithmetic_ne_zero_lem_308 (t t' : K) : 0 ≤ convex_measure_eq_lem_1400 v t t' := le_max_left _ _

end Order

namespace AbelianHeightsNs12
variable {K : Type} [Field K] (X : AbelianHeightsNs12 K) {u u' u'' : K}

theorem matrix_linear_ne_zero_lem_18 (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.prop_fld_1862 u h)

theorem core_arithmetic_le_lem_3290 (h : u ∈ X.Γ) : X.IsPolynomialRingsExistsPred102 u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.prop_fld_1862 u h)

theorem convex_measure_le_lem_356 (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem artin_galois_prop_lem_1348 (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|nat_deg_exists_lem (X.val p) u - nat_deg_exists_lem (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, sum_prod_ne_zero_lem_10 _ h h']

theorem core_arithmetic_ne_zero_lem_654 (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.artin_galois_prop_lem_1348 h h', X.artin_galois_prop_lem_1348 h' h, abs_sub_comm]

theorem core_arithmetic_le_lem_1136 (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.artin_galois_prop_lem_1348 h h'', X.artin_galois_prop_lem_1348 h h', X.artin_galois_prop_lem_1348 h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem core_arithmetic_le_lem_3382 {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.computable_eq_lem_26 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.convex_measure_le_lem_356 _) (mem_univ i)

end AbelianHeightsNs12

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem convex_measure_iff_lem_300 (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ matrix_linear_eq_lem_60 b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem card_sum_le_lem_62 (b : ι → K → ℝ) (Y : Finset K) : matrix_linear_eq_lem_60 b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem ConvexMeasureNs12.witt_subspace_le_lem_1034 {A : Finset K} (h : ConvexMeasureNs12 A b) : matrix_linear_eq_lem_60 b A ≤ Fintype.card ι := by
  simpa [matrix_linear_eq_lem_60] using sum_le_card_nsmul univ (fun i => mass_2 (b i) A) 1 fun i _ => (h i).2

theorem sum_le_lem_964 {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : mvpolyPolyIdealDef b Z ≤ ∑ k ∈ s, mvpolyPolyIdealDef b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc mvpolyPolyIdealDef b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, mvpolyPolyIdealDef b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end Corollaries.WittSubspaceNs746
