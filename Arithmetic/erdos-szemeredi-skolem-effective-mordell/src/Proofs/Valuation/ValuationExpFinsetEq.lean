module
public import Proofs.Integration.IntegralNumberFieldPlace2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4405
open Finset

section Order
variable {K : Type} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ))) {x y : K}

theorem aux_lem_136 (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_61 v (x * y) = aux_sym_61 v x + aux_sym_61 v y := by
  rw [aux_sym_61, aux_sym_61, aux_sym_61, map_mul, WithZero.log_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy), neg_add]

theorem aux_eq_lem_15486 (x : K) : aux_sym_61 v x⁻¹ = -aux_sym_61 v x := by rw [aux_sym_61, aux_sym_61, map_inv₀, WithZero.log_inv]

theorem aux_eq_lem_10546 (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_61 v (x / y) = aux_sym_61 v x - aux_sym_61 v y := by
  rw [div_eq_mul_inv, aux_lem_136 v hx (inv_ne_zero hy), aux_eq_lem_15486, sub_eq_add_neg]

theorem aux_sym_285 (x : K) : aux_sym_61 v (-x) = aux_sym_61 v x := by rw [aux_sym_61, aux_sym_61, v.map_neg]

theorem exp_iff_lem_7 (hx : x ≠ 0) (m : ℤ) : m ≤ aux_sym_61 v x ↔ v x ≤ WithZero.exp (-m) := by
  rw [aux_sym_61, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hx)]

theorem aux_iff_lem_1393 (hx : x ≠ 0) : aux_sym_61 v x = 0 ↔ v x = 1 := by
  rw [aux_sym_61, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, WithZero.log_one]⟩
  rw [← WithZero.exp_log (v.ne_zero_iff.2 hx), h, WithZero.exp_zero]

theorem sum_le_of_finset_lem_37 {ι : Type} {s : Finset ι} {z : ι → K} {m : ℤ} (h : ∀ i ∈ s, z i ≠ 0 → m ≤ aux_sym_61 v (z i))
    (hs : ∑ i ∈ s, z i ≠ 0) : m ≤ aux_sym_61 v (∑ i ∈ s, z i) := by
  refine (exp_iff_lem_7 v hs m).2 (v.map_sum_le fun i hi => ?_)
  by_cases hz : z i = 0
  · simp [hz]
  · exact (exp_iff_lem_7 v hz m).1 (h i hi hz)

theorem aux_lem_25731 (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_61 v x < aux_sym_61 v y) : x + y ≠ 0 ∧ aux_sym_61 v (x + y) = aux_sym_61 v x := by
  have aux_sym_6589 : v y < v x := by
    rw [aux_sym_61, aux_sym_61, neg_lt_neg_iff] at h
    exact (WithZero.log_lt_log (v.ne_zero_iff.2 hy) (v.ne_zero_iff.2 hx)).1 h
  have := v.map_add_eq_of_lt_left aux_sym_6589
  exact ⟨v.ne_zero_iff.1 (this ▸ v.ne_zero_iff.2 hx), by rw [aux_sym_61, aux_sym_61, this]⟩

theorem aux_le_lem_4159 (t t' : K) : 0 ≤ aux_sym_2126 v t t' := le_max_left _ _

end Order

namespace AuxNs183
variable {K : Type} [Field K] (X : AuxNs183 K) {u u' u'' : K}

theorem aux_sym_356 (h : u ∈ X.Γ) : u ≠ 0 := left_ne_zero_of_mul_eq_one (X.fld_2351 u h)

theorem aux_eq_lem_7884 (h : u ∈ X.Γ) : X.aux_sym_2528 u = u⁻¹ := eq_inv_of_mul_eq_one_right (X.fld_2351 u h)

theorem aux_sym_1094 (u : K) : 0 ≤ X.size u :=
  sum_nonneg fun p _ => mul_nonneg (Int.cast_nonneg (abs_nonneg _)) (X.w_nonneg p)

theorem aux_lem_13690 (h : u ≠ 0) (h' : u' ≠ 0) :
    X.size (u / u') = ∑ p, (|aux_sym_61 (X.val p) u - aux_sym_61 (X.val p) u'| : ℤ) * X.w p := by
  simp only [size, aux_eq_lem_10546 _ h h']

theorem aux_eq_lem_13900 (h : u ≠ 0) (h' : u' ≠ 0) : X.size (u / u') = X.size (u' / u) := by
  simp only [X.aux_lem_13690 h h', X.aux_lem_13690 h' h, abs_sub_comm]

theorem aux_le_lem_1647 (h : u ≠ 0) (h' : u' ≠ 0) (h'' : u'' ≠ 0) :
    X.size (u / u'') ≤ X.size (u / u') + X.size (u' / u'') := by
  rw [X.aux_lem_13690 h h'', X.aux_lem_13690 h h', X.aux_lem_13690 h' h'', ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← add_mul, ← Int.cast_add]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (abs_sub_le _ _ _)) (X.w_nonneg p)

theorem aux_le_lem_5193 {ι : Type} [Fintype ι] (z : ι → K) (i : ι) : X.size (z i) ≤ X.aux_decl_250 z :=
  single_le_sum (f := fun i => X.size (z i)) (fun _ _ => X.aux_sym_1094 _) (mem_univ i)

end AuxNs183

section Weights
variable {K ι : Type} [Fintype ι] {b : ι → K → ℝ}

theorem aux_le_lem_8474 (b : ι → K → ℝ) (Y : Finset K) : 0 ≤ aux_sym_134 b Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sum_eq_of_finset_lem_51 (b : ι → K → ℝ) (Y : Finset K) : aux_sym_134 b Y = ∑ u ∈ Y, ∑ i, b i u ^ 2 := sum_comm

theorem AuxNs28.aux_le_lem_8173 {A : Finset K} (h : AuxNs28 A b) : aux_sym_134 b A ≤ Fintype.card ι := by
  simpa [aux_sym_134] using sum_le_card_nsmul univ (fun i => aux_sym_127 (b i) A) 1 fun i _ => (h i).2

theorem sum_le_of_finset_lem_72 {κ : Type} (hb : ∀ i u, 0 ≤ b i u) {Z : Finset (ι → K)} (s : Finset κ)
    (W : κ → Finset (ι → K)) (h : ∀ z ∈ Z, ∃ k ∈ s, z ∈ W k) : aux_sym_257 b Z ≤ ∑ k ∈ s, aux_sym_257 b (W k) := by
  classical
  have hp : ∀ z : ι → K, 0 ≤ ∏ i, b i (z i) := fun z => prod_nonneg fun i _ => hb i _
  calc aux_sym_257 b Z ≤ ∑ z ∈ Z, ∑ k ∈ s, if z ∈ W k then ∏ i, b i (z i) else 0 := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, hz⟩ := h z hz
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if z ∈ W k then ∏ i, b i (z i) else 0)
          (fun k _ => by split_ifs; exacts [hp z, le_rfl]) hk)
        simp only [hz, ite_true]
    _ ≤ ∑ k ∈ s, aux_sym_257 b (W k) := by
        rw [sum_comm]
        refine sum_le_sum fun k _ => ?_
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hp z

end Weights

end AuxNs3019.AuxNs4405
